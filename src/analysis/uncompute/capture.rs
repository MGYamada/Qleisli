//! Strict recognition of one ordinary, straight-line, local-owner exit.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
use super::*;
use crate::frontend::{
    ast::*,
    diagnostic::{DiagnosticBoundary, QuantumOwnershipBoundary},
    lexer::{TokenKind, lex},
    parser::parse_module,
    project::{ImportOrigin, ModuleOrigin, SourceModule},
};

fn block(f: &Decl) -> Result<&Block> {
    match &f.body {
        FnBody::Quantum(b) => Ok(b),
        _ => Err("expected a quantum body".into()),
    }
}

fn binding(stmt: &Stmt) -> Result<(&Pattern, &Expr)> {
    match &stmt.kind {
        StmtKind::Let { pattern, value } => Ok((pattern, value)),
        _ => Err("unsupported statement at local exit".into()),
    }
}

fn name(p: &Pattern) -> Result<&str> {
    match &p.kind {
        PatternKind::Name(x) => Ok(&x.text),
        _ => Err("expected one named owner".into()),
    }
}

fn pair(p: &Pattern) -> Result<(&Pattern, &Pattern)> {
    if let PatternKind::Tuple(v) = &p.kind {
        if let [x, y] = v.as_slice() {
            return Ok((x, y));
        }
    }
    Err("expected two ordered owners".into())
}

fn owner(e: &Expr) -> Result<&str> {
    match &e.kind {
        ExprKind::Name(x) => Ok(&x.text),
        _ => Err("expected a direct owner".into()),
    }
}

fn call<'a>(e: &'a Expr, target: &str, arity: usize) -> Result<&'a [Expr]> {
    if let ExprKind::Call {
        callee,
        static_args,
        args,
    } = &e.kind
    {
        if callee.text == target && static_args.is_empty() && args.len() == arity {
            return Ok(args);
        }
    }
    Err(format!("expected direct {target} with {arity} arguments"))
}

fn width(ty: &Type) -> Result<usize> {
    if let TypeKind::Q(t) = &ty.kind {
        match &t.kind {
            TypeKind::Bit => return Ok(1),
            TypeKind::Tuple(v) if v.len() == 2 && v.iter().all(|x| x.kind == TypeKind::Bit) => {
                return Ok(2);
            }
            _ => (),
        }
    }
    Err("expected Q<Bit> or Q<(Bit,Bit)>".into())
}

fn signature(f: &Decl) -> Result<(&str, usize)> {
    let [p] = f.params.as_slice() else {
        return Err("expected unary contract".into());
    };
    let n = width(&p.ty)?;
    if f.kind != FnKind::Unitary
        || !f.static_params.is_empty()
        || !f.requires.is_empty()
        || p.access.is_some()
        || width(&f.return_type)? != n
    {
        return Err("expected a closed, same-space unitary fn".into());
    }
    Ok((name(&p.pattern)?, n))
}

fn bundled(m: &SourceModule, module: &str, gate: &str) -> Result<()> {
    if !m
        .imports
        .get(gate)
        .is_some_and(|i| i.origin == ImportOrigin::Bundled && i.module == module && i.name == gate)
        || m.ast.decls.iter().any(|d| d.name.text == gate)
    {
        return Err(format!("expected bundled {module}::{gate}"));
    }
    Ok(())
}

fn span(s: Span) -> Value {
    Value::Array(vec![number(s.start), number(s.end)])
}

pub(super) struct Capture {
    pub project: Project,
    pub problem: Value,
    pub n: usize,
    pub implementation: String,
    pub specification: String,
    pub original: String,
}

pub(super) fn capture(mut project: Project, kernel: &Kernel) -> Result<Capture> {
    let mut deps = Identity::new("qleisli.qraii.dependencies.v1");
    deps.add(project.edition().as_str().as_bytes());
    deps.add(env!("CARGO_PKG_VERSION").as_bytes());
    for (module, m) in &project.modules {
        if m.origin == ModuleOrigin::Local && module != "main" {
            return Err("pilot requires one local main module".into());
        }
        deps.add(module.as_bytes());
        if module != "main" {
            deps.add(m.source.as_bytes());
        }
        if let Some(manifest) = project.module_manifest(module) {
            deps.add(manifest.source().as_bytes())
        }
    }
    let m = project.modules.get("main").ok_or("missing main module")?;
    if m.source.len() > 65536 {
        return Err("qRAII source limit (64 KiB)".into());
    }
    let find = |id: &str| -> Result<&Decl> {
        let mut decls = m.ast.decls.iter().filter(|d| d.name.text == id);
        let d = decls.next().ok_or("expected local contract functions")?;
        if decls.next().is_some() {
            return Err("ambiguous contract declaration".into());
        }
        Ok(d)
    };
    let main = find("main")?;
    let mut sites = block(main)?.statements.iter().filter_map(|s| {
        let (_, value) = binding(s).ok()?;
        if let ExprKind::ApplyContract {
            implementation,
            specification,
            input,
        } = &value.kind
        {
            Some((value, implementation, specification, input))
        } else {
            None
        }
    });
    let (site, imp, spec, input) = sites
        .next()
        .ok_or("missing direct apply_contract(F, V, input) in main")?;
    owner(input)?;
    let f = find(&imp.text)?;
    let v = find(&spec.text)?;
    let (param, n) = signature(f)?;
    let tokens = lex(&m.source).map_err(|e| e.message)?;
    let uses = |id: &str| {
        tokens
            .iter()
            .filter(|t| matches!(&t.kind,TokenKind::Ident(x) if x==id))
            .count()
    };
    if sites.next().is_some()
        || tokens
            .iter()
            .filter(|t| t.kind == TokenKind::ApplyContract)
            .count()
            != 1
        || imp.text == spec.text
        || uses(&imp.text) != 2
        || uses(&spec.text) != 2
        || signature(v)?.1 != n
        || m.ast.decls.len() != 3
        || !m.ast.type_decls.is_empty()
        || main.kind != FnKind::Observe
        || ["qrJoint", "qrPair", "qrScratch", "qrLogical"]
            .iter()
            .any(|id| uses(id) != 0)
    {
        return Err(
            "expected one unambiguous apply_contract and independent local unitary specification"
                .into(),
        );
    }
    let gate = compute(n);
    for (module, id) in [
        ("std::gate", gate),
        ("std::gate", "z"),
        ("std::state", "init0"),
    ] {
        bundled(m, module, id)?
    }
    let body = block(f)?;
    let (steps, controls) = if n == 1 {
        (body.statements.as_slice(), vec![param])
    } else {
        let (split, rest) = body.statements.split_first().ok_or("missing split")?;
        let (p, e) = binding(split)?;
        let (x, y) = pair(p)?;
        if owner(&call(e, "split", 1)?[0])? != param || name(x)? == name(y)? {
            return Err("invalid split owners".into());
        }
        (rest, vec![name(x)?, name(y)?])
    };
    let (init, forward, phase) = match steps {
        [forward, phase] => (None, forward, phase),
        [init, forward, phase] => (Some(binding(init)?), forward, phase),
        _ => return Err("expected a compute followed by one auxiliary phase".into()),
    };
    let (p, u) = binding(forward)?;
    let args = call(u, gate, n + 1)?;
    let allocation = if let Some((p, e)) = init {
        if name(p)? != owner(&args[n])? || controls.contains(&name(p)?) {
            return Err("local initialization lost or aliases data".into());
        }
        e
    } else {
        &args[n]
    };
    call(allocation, "init0", 0)?;
    let (data, aux) = pair(p)?;
    let returned = if n == 1 {
        vec![name(data)?]
    } else {
        let (x, y) = pair(data)?;
        vec![name(x)?, name(y)?]
    };
    let a = name(aux)?;
    let (phase_out, z) = binding(phase)?;
    let live = name(phase_out)?;
    let output = if n == 1 {
        vec![owner(&body.result)?]
    } else {
        call(&body.result, "join", 2)?
            .iter()
            .map(owner)
            .collect::<Result<Vec<_>>>()?
    };
    if args[..n].iter().map(owner).collect::<Result<Vec<_>>>()? != controls
        || owner(&call(z, "z", 1)?[0])? != a
        || returned != output
        || returned.contains(&a)
        || returned.contains(&live)
        || (n == 2 && returned[0] == returned[1])
    {
        return Err("lost, aliased or reordered owner at exit".into());
    }
    // Only elaborate the exact local flagged by the ordinary ownership
    // checker. This diagnostic is a targeting guard, never a discharge.
    let Err(failure) = project.check_entry_with_related(kernel) else {
        return Err("no local ownership obligation".into());
    };
    let diagnostic = failure.diagnostic;
    if diagnostic.boundary
        != Some(DiagnosticBoundary::QuantumOwnership(
            QuantumOwnershipBoundary::ImplicitDisposal,
        ))
        || !diagnostic
            .primary
            .is_some_and(|p| p.path == m.path && p.span == phase_out.span)
    {
        return Err(format!("original source: {}", diagnostic.message));
    }
    let source = &m.source;
    let problem = Value::object([
        ("source_sha256", string(sha256(source.as_bytes()))),
        ("dependencies_sha256", string(deps.finish())),
        ("implementation", string(&imp.text)),
        ("specification", string(&spec.text)),
        (
            "specification_sha256",
            string(sha256(&source.as_bytes()[v.span.start..v.span.end])),
        ),
        ("contract", span(site.span)),
        ("allocation", span(allocation.span)),
        ("compute", span(u.span)),
        ("phase", span(z.span)),
        ("exit", span(body.result.span)),
        ("local", string(live)),
        (
            "data",
            Value::Array(returned.iter().map(|id| string(*id)).collect()),
        ),
        ("goal", goal(n)),
    ]);
    // Two non-executable projections. The first exposes the original W on
    // all axes. The second reserves exactly one call site and checks V
    // independently of any proposed cleanup. Never run either projection.
    let basis = if n == 1 { "Bit" } else { "(Bit,Bit)" };
    let ty = format!("Q<({basis},Bit)>");
    let body_start = body.statements[0].span.start;
    let statements = format!(
        "{}qrScratch{}",
        &source[body_start..allocation.span.start],
        &source[allocation.span.end..body.result.span.start]
    );
    let tail = &source[body.result.span.start..body.result.span.end];
    let logical = if n == 1 {
        "z(q)"
    } else {
        "let (x,y)=split(q); let (x,y)=controlled(z)(x,y); join(x,y)"
    };
    let projection = format!(
        "pub unitary fn qrJoint(qrPair: {ty}) -> {ty} {{
        let ({param}, qrScratch) = split(qrPair);
        {statements} join({tail}, {live})
    }}
    unitary fn qrLogical(q: Q<{basis}>) -> Q<{basis}> {{ {logical} }}"
    );
    let implementation = imp.text.clone();
    let specification = spec.text.clone();
    let mut edits = [(f.span, projection), (imp.span, "qrLogical".to_owned())];
    edits.sort_by_key(|(s, _)| std::cmp::Reverse(s.start));
    let m = project
        .modules
        .get_mut("main")
        .ok_or("missing main module")?;
    let original = m.source.clone();
    for (s, text) in edits {
        m.source.replace_range(s.start..s.end, &text);
    }
    m.ast = parse_module(&m.source).map_err(|e| e.message)?;
    Ok(Capture {
        project,
        problem,
        n,
        implementation,
        specification,
        original,
    })
}
