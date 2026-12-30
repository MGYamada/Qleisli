//! Decode the *implementation* of a checked hierarchy in written port order.
//! No source names, proof targets or proposed gate names are used for matching.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::{Error, commands::Failure};
use crate::interchange::{
    hierarchical::NativeChecked,
    json::{self, Value},
};

const LIMIT: usize = 8192;
type Result<T> = std::result::Result<T, Failure>;
fn unsupported(why: &'static str) -> Failure {
    Error::Unsupported(why).into()
}
fn bad() -> Failure {
    unsupported("outside the straight-line gate profile")
}
fn limit() -> Failure {
    Error::WorkLimit.into()
}
fn at(v: &Value) -> Result<usize> {
    v.number()?.try_into().map_err(|_| limit())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    H,
    X,
    Z,
    S,
    Sdg,
    T,
    Tdg,
    Cnot,
}
impl Kind {
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::H => "H",
            Self::X => "X",
            Self::Z => "Z",
            Self::S => "S",
            Self::Sdg => "Sdg",
            Self::T => "T",
            Self::Tdg => "Tdg",
            Self::Cnot => "CNOT",
        }
    }

    fn adjoint(self) -> Self {
        match self {
            Self::S => Self::Sdg,
            Self::Sdg => Self::S,
            Self::T => Self::Tdg,
            Self::Tdg => Self::T,
            Self::H | Self::X | Self::Z | Self::Cnot => self,
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub(super) struct Gate {
    pub kind: Kind,
    pub wire: usize,
    pub control: Option<usize>,
    pub end: bool,
}
#[derive(Clone, Debug)]
pub(super) struct Circuit {
    pub gates: Vec<Gate>,
    // Output slot -> physical input slot. A rewire does not emit a SWAP.
    pub layout: Vec<usize>,
}
fn axes(side: &Value) -> Result<Vec<u64>> {
    if !side.field("classical")?.array()?.is_empty() {
        return Err(bad());
    }
    let mut a = vec![];
    for p in side.field("quantum")?.array()? {
        for w in p.field("axes")?.array()? {
            a.push(w.number()?);
        }
    }
    if a.len() > 4 {
        return Err(unsupported("at most four logical wires"));
    }
    Ok(a)
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Profile {
    Target,
    FixedOutputs,
    OrderedOutputs,
}

impl Circuit {
    fn new(n: usize) -> Self {
        Self {
            gates: vec![],
            layout: (0..n).collect(),
        }
    }
    fn gate(&mut self, kind: Kind, wire: usize, control: Option<usize>) {
        self.gates.push(Gate {
            kind,
            wire,
            control,
            end: false,
        });
    }
    fn append(&mut self, c: &Self, offset: usize, remaining: &mut usize) -> Result<()> {
        let end = offset + c.layout.len();
        let wires = self.layout.get_mut(offset..end).ok_or_else(bad)?;
        crate::frontend::work::charge(
            "target_expansion",
            "copy_units",
            LIMIT * 32,
            LIMIT * 32 - *remaining,
            1 + c.gates.len(),
        );
        *remaining = remaining.checked_sub(1 + c.gates.len()).ok_or_else(limit)?;
        crate::frontend::work::peak(
            "target_gates",
            "gates",
            LIMIT,
            self.gates.len(),
            c.gates.len(),
        );
        if self.gates.len() + c.gates.len() > LIMIT {
            return Err(limit());
        }
        for g in &c.gates {
            self.gates.push(Gate {
                kind: g.kind,
                end: g.end,
                wire: wires[g.wire],
                control: g.control.map(|i| wires[i]),
            });
        }
        let before = wires.to_vec();
        for (w, &i) in wires.iter_mut().zip(&c.layout) {
            *w = before[i];
        }
        Ok(())
    }
    fn inverse(&mut self) {
        self.gates.reverse();
        let mut end = true;
        for g in &mut self.gates {
            g.kind = g.kind.adjoint();
            std::mem::swap(&mut end, &mut g.end);
        }
        for (i, w) in self.layout.clone().into_iter().enumerate() {
            self.layout[w] = i;
        }
        for g in &mut self.gates {
            g.wire = self.layout[g.wire];
            g.control = g.control.map(|i| self.layout[i]);
        }
    }
    pub(super) fn decode(checked: &NativeChecked, profile: Profile) -> Result<Self> {
        let graph = json::parse(checked.payload())?;
        let defs = graph.field("definitions")?.array()?;
        crate::frontend::work::charge("target_definitions", "definitions", LIMIT, 0, defs.len());
        if defs.len() > LIMIT {
            return Err(limit());
        }
        let root = at(graph.field("entry")?.field("implementation")?)?;
        let mut table: Vec<Circuit> = Vec::new();
        // Bound aggregate copying across shared nodes separately from final gates.
        let mut remaining = LIMIT * 32;
        crate::frontend::work::charge("target_expansion", "copy_units", remaining, 0, 0);
        for node in defs {
            let intf = node.field("interface")?;
            let inputs = intf.field("inputs")?;
            let a = axes(inputs)?;
            let b = axes(intf.field("outputs")?)?;
            let n = a.len();
            if n != b.len() || node.field("effect")?.text()? != "unitary" {
                return Err(bad());
            }
            let mut c = Self::new(n);
            let body = node.field("body")?;
            let child = |v: &Value| -> Result<&Circuit> { table.get(at(v)?).ok_or_else(bad) };
            match body.field("tag")?.text()? {
                "rewire" => {
                    c.layout = body
                        .field("permutation")?
                        .field("axes")?
                        .array()?
                        .iter()
                        .map(at)
                        .collect::<Result<_>>()?;
                }
                "structural" => {
                    c.layout = b
                        .iter()
                        .map(|w| a.iter().position(|x| x == w).ok_or_else(bad))
                        .collect::<Result<_>>()?;
                }
                "sequence" => {
                    for ch in body.field("children")?.array()? {
                        let sub = child(ch)?;
                        if sub.layout.len() != n {
                            return Err(bad());
                        }
                        c.append(sub, 0, &mut remaining)?;
                    }
                    // Recognize the exact single-wire decomposition of X. Keep
                    // arbitrary control bodies and relative phases out of CNOT.
                    if n == 1
                        && c.gates
                            .iter()
                            .map(|g| g.kind)
                            .eq([Kind::H, Kind::Z, Kind::H])
                    {
                        c.gates.clear();
                        c.gate(Kind::X, 0, None);
                    }
                }
                "tensor" => {
                    let l = child(body.field("left")?)?;
                    let r = child(body.field("right")?)?;
                    if n != l.layout.len() + r.layout.len() {
                        return Err(bad());
                    }
                    c.append(l, 0, &mut remaining)?;
                    c.append(r, l.layout.len(), &mut remaining)?;
                }
                "inverse" | "repeat" => {
                    let sub = child(body.field("definition")?)?;
                    if sub.layout.len() != n {
                        return Err(bad());
                    }
                    if body.field("tag")?.text()? == "inverse" {
                        c.append(sub, 0, &mut remaining)?;
                        c.inverse();
                    } else {
                        let times = at(body.field("count")?)?;
                        crate::frontend::work::peak(
                            "target_repetitions",
                            "iterations",
                            LIMIT,
                            0,
                            times,
                        );
                        if times > LIMIT {
                            return Err(limit());
                        }
                        for _ in 0..times {
                            c.append(sub, 0, &mut remaining)?;
                        }
                    }
                }
                "control" => {
                    let sub = child(body.field("definition")?)?;
                    if n != 2
                        || !body.field("polarity")?.boolean()?
                        || sub.layout != [0]
                        || !sub.gates.iter().map(|g| g.kind).eq([Kind::X])
                    {
                        return Err(unsupported("only positive single-control X is supported"));
                    }
                    c.gate(Kind::Cnot, 1, Some(0));
                }
                "leaf" if n == 1 => {
                    let raw = json::parse(body.field("program")?.text()?.as_bytes())?;
                    let p = raw
                        .field("programs")?
                        .array()?
                        .get(at(raw.field("root")?)?)
                        .ok_or_else(bad)?;
                    for op in p.field("operations")?.array()? {
                        if op.field("tag")?.text()? != "gate" {
                            return Err(bad());
                        }
                        crate::frontend::work::peak(
                            "target_gates",
                            "gates",
                            LIMIT,
                            c.gates.len(),
                            1,
                        );
                        if c.gates.len() >= LIMIT {
                            return Err(bad());
                        }
                        let k = match op.field("gate")?.text()? {
                            "h" => Kind::H,
                            "x" => Kind::X,
                            "z" => Kind::Z,
                            "t" => Kind::T,
                            _ => return Err(bad()),
                        };
                        c.gate(k, 0, None);
                    }
                }
                "dyadic_phase" if n == 1 => {
                    let kind = match (at(body.field("j")?)?, at(body.field("k")?)?) {
                        (1, 1) => Kind::Z,
                        (1, 2) => Kind::S,
                        (3, 2) => Kind::Sdg,
                        (1, 3) => Kind::T,
                        (7, 3) => Kind::Tdg,
                        _ => {
                            return Err(unsupported(
                                "dyadic phase outside the exact Clifford+T reference mapping",
                            ));
                        }
                    };
                    c.gate(kind, 0, None);
                }
                _ => return Err(bad()),
            }
            let mut perm = c.layout.clone();
            perm.sort_unstable();
            if !perm.iter().copied().eq(0..n) {
                return Err(bad());
            }
            if n == 2 && body.field("tag")?.text()? == "sequence" && c.layout == [0, 1] {
                if let Some(g) = c.gates.last_mut() {
                    g.end = true;
                }
            }
            table.push(c);
        }
        let result = table.get(root).ok_or_else(bad)?;
        if profile != Profile::Target {
            let intf = defs[root].field("interface")?;
            // Do not identify distinct basis trees by dimension.
            for side in ["inputs", "outputs"] {
                let ports = intf.field(side)?.field("quantum")?.array()?;
                if !(1..=2).contains(&ports.len()) || ports.len() != result.layout.len() {
                    return Err(bad());
                }
                for port in ports {
                    let basis = port.field("basis")?.array()?;
                    if basis.len() != 1 || basis[0].field("tag")?.text()? != "bit" {
                        return Err(bad());
                    }
                }
            }
            if profile == Profile::FixedOutputs
                && !result.layout.iter().copied().eq(0..result.layout.len())
            {
                return Err(unsupported("nonidentity output wire permutation"));
            }
        }
        Ok(result.clone())
    }
}
