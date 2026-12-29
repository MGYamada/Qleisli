//! Opt-in observations at enforcing counters. No observation participates in
//! the judgment, creates an accepted handle or predicts a simulation result.
// Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

use super::{ast::Span, diagnostic::coordinates, resolve::DefId};
use crate::interchange::json::{self, Value};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

thread_local! {
    static ACTIVE: RefCell<Option<Report>> = const { RefCell::new(None) };
}

/// Only command frontends opt in. Restore a surrounding capture on unwind.
pub fn capture<T>(enabled: bool, action: impl FnOnce() -> T) -> (T, Option<Report>) {
    if !enabled {
        return (action(), None);
    }
    struct Restore(Option<Report>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.replace(self.0.take());
        }
    }
    let _restore = Restore(ACTIVE.replace(Some(Report::default())));
    let result = action();
    (result, ACTIVE.take())
}

#[inline]
fn observe(f: impl FnOnce(&mut Report)) {
    ACTIVE.with_borrow_mut(|active| {
        if let Some(report) = active {
            f(report);
        }
    });
}

/// Declare an independent check before selection. A QLT suite starts a new
/// entry for each assertion while retaining its single reservation budget.
pub fn begin(route: &str, entry: &str, profile: &str, scope: &'static str) {
    observe(|report| {
        report.current = None;
        report.entries.push(Entry {
            route: route.to_owned(),
            entry: entry.to_owned(),
            profile: profile.to_owned(),
            scope,
            ..Entry::default()
        });
    });
}

/// Update a negotiated route after automatic profile selection.
pub fn profile(name: &str) {
    observe(|report| {
        if let Some(entry) = report.entries.last_mut() {
            entry.profile = name.to_owned();
        }
    });
}

pub fn assertion(file: &str, name: &str, ordinal: usize) {
    observe(|report| {
        if let Some(entry) = report.entries.last_mut() {
            entry.assertion = Some(format!("{file}#{ordinal} {name}"));
        }
    });
}

pub fn finish(success: bool) {
    observe(|report| {
        if let Some(entry) = report.entries.last_mut() {
            entry.complete = Some(success);
        }
    });
}

#[derive(Default)]
pub struct Report {
    entries: Vec<Entry>,
    shared: BTreeMap<Key, Meter>,
    current: Option<Visit>,
    window: Option<Window>,
}

#[derive(Clone, Copy)]
struct Window {
    limit: usize,
    offset: usize,
    per_shot: Option<usize>,
}

/// A single-shot backend receives the tighter of the shot and remaining
/// aggregate limits. Retain both original ceilings for its actual charges.
pub struct Shot(Option<Window>);

impl Drop for Shot {
    fn drop(&mut self) {
        observe(|report| report.window = self.0);
    }
}

pub fn shot(limit: usize, offset: usize, per_shot: Option<usize>) -> Option<Shot> {
    ACTIVE.with_borrow_mut(|active| {
        Some(Shot(active.as_mut()?.window.replace(Window {
            limit,
            offset,
            per_shot,
        })))
    })
}

pub(crate) fn execution(limit: usize, used: usize, amount: usize) {
    observe(|report| {
        let Some(entry) = report.entries.last_mut() else {
            return;
        };
        let unit = "execution_steps";
        let charged = amount <= limit.saturating_sub(used);
        let (total, offset) = if let Some(window) = report.window {
            if let Some(max) = window.per_shot {
                let key = Key {
                    name: "simulation_per_shot",
                    unit,
                    limit: max,
                };
                let meter = entry.budgets.entry(key).or_default();
                if amount > max.saturating_sub(used) {
                    meter.charge(key, used, amount, None);
                } else if charged {
                    meter.used = meter.used.max(used.saturating_add(amount));
                }
            }
            (window.limit, window.offset)
        } else {
            (limit, 0)
        };
        let key = Key {
            name: "simulation",
            unit,
            limit: total,
        };
        let aggregate = offset.saturating_add(used);
        let requested = if charged || amount > total.saturating_sub(aggregate) {
            amount
        } else {
            0
        };
        entry
            .budgets
            .entry(key)
            .or_default()
            .charge(key, aggregate, requested, None);
    });
}

#[derive(Default)]
struct Entry {
    route: String,
    profile: String,
    entry: String,
    scope: &'static str,
    assertion: Option<String>,
    complete: Option<bool>,
    budgets: BTreeMap<Key, Meter>,
    passes: Vec<PassMeters>,
    contributors: BTreeMap<DefId, Contributor>,
    roots: Vec<Root>,
}

/// Body subtotals follow project check order and include nested expansions.
/// They share the enclosing limits and never reserve another allowance.
struct Root {
    id: DefId,
    source: usize,
    exact: usize,
    complete: bool,
}

pub(super) fn root(id: DefId, source: usize, exact: usize, complete: bool) {
    observe(|report| {
        if let Some(entry) = report.entries.last_mut() {
            entry.roots.push(Root {
                id,
                source,
                exact,
                complete,
            });
        }
    });
}

struct Contributor {
    function: String,
    module: String,
    line: usize,
    column: usize,
}

struct Visit {
    id: DefId,
    charged: BTreeSet<Key>,
}

/// A stack frame follows nested expansions, including error returns.
pub(super) struct Frame(Option<Visit>);

impl Drop for Frame {
    fn drop(&mut self) {
        observe(|report| report.current = self.0.take());
    }
}

pub(super) fn enter<'a>(
    id: DefId,
    details: impl FnOnce() -> (&'a (String, String), &'a str, Span),
) -> Option<Frame> {
    ACTIVE.with_borrow_mut(|active| {
        let report = active.as_mut()?;
        let entry = report.entries.last_mut()?;
        entry.contributors.entry(id).or_insert_with(|| {
            let ((module, name), source, span) = details();
            let (line, column) = coordinates(source, span).unwrap_or_default();
            Contributor {
                function: format!("{module}::{name}"),
                module: module.to_owned(),
                line,
                column,
            }
        });
        Some(Frame(report.current.replace(Visit {
            id,
            charged: BTreeSet::new(),
        })))
    })
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    name: &'static str,
    unit: &'static str,
    limit: usize,
}

/// Each Raw producer and replay has fresh counters, including the passes
/// that check control witnesses before lowering the selected subject.
/// Keep the contributors of the peak (or refused) pass with its total.
pub(crate) struct Pass;

struct PassMeters {
    names: &'static [&'static str],
    budgets: BTreeMap<Key, Meter>,
}

pub(crate) fn pass(names: &'static [&'static str]) -> Option<Pass> {
    ACTIVE.with_borrow_mut(|active| {
        let entry = active.as_mut()?.entries.last_mut()?;
        entry.passes.push(PassMeters {
            names,
            budgets: BTreeMap::new(),
        });
        Some(Pass)
    })
}

impl Drop for Pass {
    fn drop(&mut self) {
        observe(|report| {
            let Some(entry) = report.entries.last_mut() else {
                return;
            };
            let Some(pass) = entry.passes.pop() else {
                return;
            };
            // Retain only completed passes here. A parent still accumulating
            // operations keeps its own contributors until it also finishes.
            for (key, meter) in pass.budgets {
                let peak = entry.budgets.entry(key).or_default();
                if meter.refused || (!peak.refused && meter.used >= peak.used) {
                    *peak = meter;
                }
            }
        });
    }
}

#[derive(Default)]
struct Meter {
    used: usize,
    next: Option<usize>,
    requested_by: Option<DefId>,
    refused: bool,
    requests: usize,
    total: usize,
    charges: BTreeMap<DefId, (usize, usize)>,
}

impl Meter {
    fn charge(&mut self, key: Key, used: usize, amount: usize, site: Option<&mut Visit>) {
        let refused = amount > key.limit.saturating_sub(used);
        let total = used.saturating_add(amount);
        let charged = if refused {
            0
        } else {
            total.saturating_sub(self.used.max(used))
        };
        if refused {
            self.used = used;
            self.next = Some(amount);
            self.requested_by = site.as_ref().map(|visit| visit.id);
            self.refused = true;
        } else if !self.refused {
            self.used = self.used.max(total);
        }
        if let Some(site) = site.filter(|_| charged != 0) {
            self.record(key, site, charged);
        }
    }

    fn record(&mut self, key: Key, site: &mut Visit, amount: usize) {
        let (units, visits) = self.charges.entry(site.id).or_default();
        *units = units.saturating_add(amount);
        *visits += usize::from(site.charged.insert(key));
    }
}

/// The enforcing caller provides the last charged total and the actual
/// requested increment. Do not reconstruct either from a diagnostic.
pub(crate) fn charge(
    name: &'static str,
    unit: &'static str,
    limit: usize,
    used: usize,
    amount: usize,
) {
    observe(|report| {
        let key = Key { name, unit, limit };
        if let Some(entry) = report.entries.last_mut() {
            let budgets = entry
                .passes
                .iter_mut()
                .rev()
                .find(|pass| pass.names.contains(&name))
                .map_or(&mut entry.budgets, |pass| &mut pass.budgets);
            budgets
                .entry(key)
                .or_default()
                .charge(key, used, amount, report.current.as_mut());
        }
    });
}

pub(crate) fn shared(
    name: &'static str,
    unit: &'static str,
    limit: usize,
    used: usize,
    amount: usize,
) {
    observe(|report| {
        let key = Key { name, unit, limit };
        report
            .shared
            .entry(key)
            .or_default()
            .charge(key, used, amount, None);
    });
}

/// Independently reset counters report their high water mark. Summing their
/// contributions would put different rows or paths under a single cap.
pub(crate) fn peak(
    name: &'static str,
    unit: &'static str,
    limit: usize,
    used: usize,
    amount: usize,
) {
    observe(|report| {
        let key = Key { name, unit, limit };
        if let Some(entry) = report.entries.last_mut() {
            entry
                .budgets
                .entry(key)
                .or_default()
                .charge(key, used, amount, None);
        }
    });
}

/// Each native invocation has its own allowance. The peak and its remaining
/// amount refer to one request, never the sum of independent limits.
pub(crate) fn request(
    name: &'static str,
    unit: &'static str,
    limit: usize,
    used: usize,
    failure: Option<Option<usize>>,
    source: bool,
) {
    observe(|report| {
        let key = Key { name, unit, limit };
        let meter = if source {
            report.shared.entry(key).or_default()
        } else if let Some(entry) = report.entries.last_mut() {
            entry.budgets.entry(key).or_default()
        } else {
            return;
        };
        meter.requests += 1;
        meter.total = meter.total.saturating_add(used);
        if let Some(next) = failure {
            meter.used = used;
            meter.next = next;
            meter.requested_by = report
                .current
                .as_ref()
                .filter(|_| !source)
                .map(|visit| visit.id);
            meter.refused = true;
        } else if !meter.refused {
            meter.used = meter.used.max(used);
        }
        if let Some(site) = report.current.as_mut().filter(|_| !source) {
            meter.record(key, site, used);
        }
    });
}

fn string(s: impl Into<String>) -> Value {
    Value::String(s.into())
}
fn number(n: usize) -> Value {
    Value::Number(n as u64)
}

impl Meter {
    fn top<'a>(&self, entry: Option<&'a Entry>) -> Vec<(&'a Contributor, usize, usize)> {
        let mut top = self
            .charges
            .iter()
            .filter_map(|(id, &(units, visits))| {
                let site = entry?.contributors.get(id)?;
                (units > 0).then_some((site, units, visits))
            })
            .collect::<Vec<_>>();
        top.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.function.cmp(&b.0.function)));
        top.truncate(5);
        top
    }

    fn scope(&self, entry: Option<&Entry>, key: Key) -> &'static str {
        match entry {
            _ if matches!(key.name, "suite_reservations" | "suite_assertions") => "suite",
            _ if matches!(key.name, "target_gates" | "target_repetitions") => "per_definition",
            _ if key.name == "simulation_per_shot" => "per_shot",
            _ if key.name == "basis_row" => "per_row",
            _ if key.name.starts_with("raw_") => "per_pass",
            _ if self.requests != 0 => "per_request",
            None => "project",
            Some(entry) => entry.scope,
        }
    }

    fn state(&self, complete: bool) -> &'static str {
        if self.refused {
            "refused"
        } else if complete {
            "measured"
        } else {
            "partial"
        }
    }

    fn render(&self, key: Key, entry: Option<&Entry>, complete: bool, text: &mut String) -> Value {
        let scope = self.scope(entry, key);
        let remaining = key.limit.saturating_sub(self.used);
        let state = self.state(complete);
        let next = self
            .next
            .map_or_else(|| "unknown".into(), |n| n.to_string());
        let _ = write!(
            text,
            "  {} [{scope}, {state}] used {} of {} {}, remaining {remaining}",
            key.name, self.used, key.limit, key.unit
        );
        let requested_by = self.requested_by.and_then(|id| {
            let site = entry?.contributors.get(&id)?;
            Some(format!(
                "{} at {}:{}:{}",
                site.function, site.module, site.line, site.column
            ))
        });
        if self.refused {
            let _ = write!(text, ", next requested {next}");
            if let Some(site) = &requested_by {
                let _ = write!(text, " by {site}");
            }
        }
        if self.requests > 0 {
            let _ = write!(
                text,
                " ({} requests, {} total, {} shown)",
                self.requests,
                self.total,
                if self.refused { "refusal" } else { "peak" }
            );
        }
        text.push('\n');
        let nested = key.name == "native_exact"
            && key.limit > crate::contract::DEFAULT_EXACT_WORK
            && self.next.is_some_and(|amount| amount <= remaining);
        if nested {
            text.push_str("    nested exact limit applies, sublimit usage unavailable\n");
        }
        let top = self
            .top(entry)
            .into_iter()
            .map(|(site, amount, visits)| {
                let _ = writeln!(
                    text,
                    "    {amount} {} at {}:{}:{} ({} visits)",
                    site.function, site.module, site.line, site.column, visits
                );
                Value::object([
                    ("function", string(&site.function)),
                    ("module", string(&site.module)),
                    ("line", number(site.line)),
                    ("column", number(site.column)),
                    ("visits", number(visits)),
                    ("used", number(amount)),
                ])
            })
            .collect();
        Value::object([
            ("name", string(key.name)),
            ("unit", string(key.unit)),
            ("scope", string(scope)),
            ("state", string(state)),
            ("limit", number(key.limit)),
            ("used", number(self.used)),
            ("remaining", number(remaining)),
            ("next_requested", self.next.map_or(Value::Null, number)),
            ("requested_by", requested_by.map_or(Value::Null, string)),
            ("nested_limit", Value::Bool(nested)),
            ("requests", number(self.requests)),
            ("request_total", number(self.total)),
            ("contributors", Value::Array(top)),
        ])
    }
}

impl Report {
    /// The local graph uses one ordinary project pass. Attribute complete and
    /// interrupted roots to their own modules, with all nested calls included
    /// once. Read the enclosing total directly from the enforcing counter.
    pub(crate) fn project_expansion(
        &self,
        mut visit: impl FnMut(&str, usize),
    ) -> Option<(usize, usize, Option<usize>)> {
        let entry = self.entries.last()?;
        let (key, meter) = entry
            .budgets
            .iter()
            .find(|(key, _)| key.name == "source_expansion" && key.unit == "work_units")?;
        for root in &entry.roots {
            if let Some(source) = entry.contributors.get(&root.id) {
                visit(&source.module, root.source);
            }
        }
        Some((key.limit, meter.used, meter.next))
    }

    fn render(&self, success: bool) -> (String, Value) {
        let mut text = String::from("Work report\n");
        let shared = self
            .shared
            .iter()
            .map(|(&key, meter)| meter.render(key, None, success, &mut text))
            .collect();
        let entries = self
            .entries
            .iter()
            .map(|entry| {
                let complete = entry.complete.unwrap_or(success);
                let _ = writeln!(
                    text,
                    "{} {} [{}] {}{}, complete {complete}",
                    entry.route,
                    entry.entry,
                    entry.scope,
                    entry.profile,
                    entry
                        .assertion
                        .as_ref()
                        .map_or_else(String::new, |label| format!(" {label:?}"))
                );
                let budgets = entry
                    .budgets
                    .iter()
                    .map(|(&key, meter)| meter.render(key, Some(entry), complete, &mut text))
                    .collect();
                let roots = entry.roots.iter().filter_map(|root| {
                    let site = entry.contributors.get(&root.id)?;
                    let _ = writeln!(text,
                        "  root {} at {}:{}:{} used {} source and {} exact work units, complete {}",
                        site.function, site.module, site.line, site.column,
                        root.source, root.exact, root.complete);
                    Some(Value::object([
                        ("function", string(&site.function)),
                        ("module", string(&site.module)),
                        ("line", number(site.line)),
                        ("column", number(site.column)),
                        ("source_used", number(root.source)),
                        ("exact_used", number(root.exact)),
                        ("complete", Value::Bool(root.complete)),
                    ]))
                }).collect();
                let execution = if entry.budgets.keys().any(|key| key.name == "simulation") {
                    "observed"
                } else {
                    "unavailable_before_execution"
                };
                let _ = writeln!(text, "  execution {execution}");
                Value::object([
                    ("route", string(&entry.route)),
                    ("entry", string(&entry.entry)),
                    ("profile", string(&entry.profile)),
                    ("scope", string(entry.scope)),
                    (
                        "assertion",
                        entry.assertion.as_ref().map_or(Value::Null, string),
                    ),
                    ("complete", Value::Bool(complete)),
                    ("execution", string(execution)),
                    ("budgets", Value::Array(budgets)),
                    ("roots", Value::Array(roots)),
                ])
            })
            .collect();
        (
            text,
            Value::object([
                ("shared", Value::Array(shared)),
                ("entries", Value::Array(entries)),
            ]),
        )
    }

    /// Send human-readable diagnostics to stderr, preserving program stdout.
    pub fn print(&self, success: bool) {
        use std::io::Write;
        let _ = std::io::stderr()
            .lock()
            .write_all(self.render(success).0.as_bytes());
    }

    /// Extend a completed CLI object. Diagnostic size cannot overturn a verdict.
    pub fn append_json(&self, document: &mut String, success: bool) {
        let bytes = json::encode(&self.render(success).1);
        let data = bytes
            .as_deref()
            .ok()
            .and_then(|bytes| std::str::from_utf8(bytes).ok())
            .unwrap_or(r#"{"state":"report_size_limit"}"#);
        if let Some(prefix) = document.trim_end().strip_suffix('}') {
            document.insert_str(prefix.len(), &format!(",\"work\":{}", data.trim_end()));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::contract::exact::{Budget, ExactError};

    #[test]
    fn exact_work_boundaries_observe_only_accepted_charges() {
        for (amount, next, remaining) in [(6, 0, 1), (7, 0, 0), (7, 1, 0)] {
            let ((result, actual), report) = capture(true, || {
                begin("check", "main::main", "finite-raw", "entry");
                let mut budget = Budget::new(7).for_entry_checks(true);
                budget.charge_source(4).unwrap();
                budget.charge(amount).unwrap();
                (budget.charge(next), budget.remaining())
            });
            assert_eq!(actual, remaining);
            assert_eq!(
                result,
                if next == 0 {
                    Ok(())
                } else {
                    Err(ExactError::WorkLimit)
                }
            );
            let (human, json) = report.unwrap().render(result.is_ok());
            let entries = json.field("entries").unwrap().array().unwrap();
            let meter = &entries[0].field("budgets").unwrap().array().unwrap()[0];
            assert_eq!(meter.field("used").unwrap(), &number(amount));
            assert_eq!(meter.field("remaining").unwrap(), &number(actual));
            assert_eq!(
                meter.field("next_requested").unwrap(),
                &if next == 0 { Value::Null } else { number(next) }
            );
            assert_eq!(human.contains("next requested 1"), next != 0);
            let shared = json.field("shared").unwrap().array().unwrap();
            assert_eq!(shared[0].field("used").unwrap(), &number(4));
        }
    }

    #[test]
    fn native_work_reports_partial_wide_allowances_without_guessing_root_usage() {
        let left = crate::contract::WIDE_PURE_LEAF_EXACT_WORK - 1;
        let used = crate::contract::DEFAULT_EXACT_WORK - 1;
        let (_, report) = capture(true, || {
            begin("check", "main::main", "finite-raw", "entry");
            request(
                "native_exact",
                "work_units",
                left,
                used,
                Some(Some(2)),
                false,
            );
        });
        let (human, json) = report.unwrap().render(false);
        let entry = &json.field("entries").unwrap().array().unwrap()[0];
        let meter = &entry.field("budgets").unwrap().array().unwrap()[0];
        assert_eq!(meter.field("nested_limit").unwrap(), &Value::Bool(true));
        assert_eq!(meter.field("remaining").unwrap(), &number(left - used));
        assert_eq!(meter.field("next_requested").unwrap(), &number(2));
        assert!(human.contains("sublimit usage unavailable"));
    }

    #[test]
    fn split_source_work_is_bounded_and_whole_checks_keep_the_aggregate() {
        let mut whole = Budget::new(7).for_entry_checks(false);
        whole.charge_source(4).unwrap();
        assert_eq!(whole.charge(4), Err(ExactError::WorkLimit));
        let mut entry = Budget::new(7).for_entry_checks(true);
        entry.charge_source(7).unwrap();
        entry.charge(7).unwrap();
        assert!(
            entry
                .charge_source(1)
                .unwrap_err()
                .to_string()
                .contains("project source identity")
        );
    }

    #[test]
    fn work_reports_restore_the_surrounding_capture_on_unwind() {
        let (_, report) = capture(true, || {
            begin("check", "outer", "raw", "entry");
            let result = std::panic::catch_unwind(|| {
                capture(true, || {
                    begin("check", "inner", "raw", "entry");
                    panic!("interrupted capture")
                });
            });
            assert!(result.is_err());
            Budget::new(7).for_entry_checks(true).charge(5).unwrap();
        });
        let report = report.unwrap();
        assert_eq!(report.entries.len(), 1);
        assert_eq!(report.entries[0].entry, "outer");
        assert_eq!(report.entries[0].budgets.values().next().unwrap().used, 5);
    }
}
