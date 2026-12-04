//! The proof certificate of W0301 on the program that `weft check` checks
//! (track P, gap 1; `docs/plan/core-ir.md` 6, "Gap 1 as built").
//!
//! For each component of the `ir` pipeline, the glue of sema
//! (`weft_sema::factgen::embed::mirrors`) builds the mirror of each body:
//! the entry body, each closure body and each clause body. The mirror reads
//! the facts of the component before the prune step of stage C1.4. The
//! certificate first makes sure that the pruned facts are the facts that
//! the checker saw. The gen sets of the mirror are those of the checker
//! ([`crate::rules::invalidated_at`]), not those of the spec.
//!
//! Two verified functions then run on each mirror:
//!
//! - `weft_verified::ir_embed::embed_errors`: the facts fit the
//!   instructions (`spec_embed_ok`, `spec_bound_ok`);
//! - `weft_verified::ir_embed::accepts`: no node uses a variable in the
//!   fixpoint of the facts of the mirror (`spec_accepts`, which is
//!   `mirror_accepts` of `proofs/link` by `lemma_accepts`).
//!
//! If both pass, `thm_ir_w0301_no_ub_checked` of `proofs/link` applies to
//! the body: no run of its B1 CFG has a use of an invalid reference, from
//! each start state that gives each reference parameter one of its groups.
//!
//! The certificate costs a second build of the IR and of the facts, so it
//! runs only on request (`weft check --proof-coverage`, `--require-proof`).

use std::collections::BTreeMap;

use weft_facts::FnFacts;
use weft_syntax::ast::Span;
use weft_syntax::diag::{Code, Diagnostic};
use weft_verified::ir_embed::{accepts, embed_errors};

use crate::driver::Checked;
use crate::rules::{invalidated_at, try_check};

/// Why a body has no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unproved {
    /// The body has no mirror: it is outside the fragment of the embedding,
    /// or the glue cannot build the mirror. The text tells why.
    Outside(String),
    /// The mirror fails the embedding check, and the checker rejects the
    /// function with W0301. The checker and the proof agree: the body can
    /// use an invalid reference.
    Rejected(String),
    /// The mirror fails the embedding check, but the checker finds no W0301
    /// error in the function. The checker and the proof disagree: this is a
    /// bug of the checker or of the glue.
    Disagreement(String),
}

impl Unproved {
    /// The reason, as text.
    pub fn reason(&self) -> &str {
        match self {
            Self::Outside(r) | Self::Rejected(r) | Self::Disagreement(r) => r,
        }
    }

    /// The kind, as one word: `outside`, `rejected` or `disagreement`.
    pub const fn kind(&self) -> &'static str {
        match self {
            Self::Outside(_) => "outside",
            Self::Rejected(_) => "rejected",
            Self::Disagreement(_) => "disagreement",
        }
    }
}

/// The proof status of one body.
pub type Status = Result<(), Unproved>;

/// The proof of one function: a component of the `ir` pipeline, with its
/// bodies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnProof {
    /// The index of the function in `Analysis::bodies`.
    pub index: usize,
    /// The function name.
    pub name: String,
    /// The unit of the function.
    pub unit: usize,
    /// The span of the entry node of the function.
    pub span: Span,
    /// The status of each body: the entry body first, then the closure and
    /// clause bodies.
    pub bodies: Vec<Status>,
}

impl FnProof {
    /// True if each body of the function has the proof.
    pub fn proved(&self) -> bool {
        self.bodies.iter().all(Result::is_ok)
    }

    /// The first body with no proof, with its index.
    pub fn first_unproved(&self) -> Option<(usize, &Unproved)> {
        self.bodies
            .iter()
            .enumerate()
            .find_map(|(k, s)| s.as_ref().err().map(|u| (k, u)))
    }
}

/// The proof coverage of a checked program.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    /// One entry for each function that the checker checked, in the order
    /// of `Analysis::bodies`.
    pub functions: Vec<FnProof>,
}

impl Coverage {
    /// The count of bodies with the proof, and the count of all bodies.
    pub fn bodies(&self) -> (usize, usize) {
        let all = self.functions.iter().map(|f| f.bodies.len()).sum();
        let proved = self
            .functions
            .iter()
            .flat_map(|f| &f.bodies)
            .filter(|s| s.is_ok())
            .count();
        (proved, all)
    }

    /// The count of functions with the proof for each body, and the count
    /// of all functions.
    pub fn functions(&self) -> (usize, usize) {
        let proved = self.functions.iter().filter(|f| f.proved()).count();
        (proved, self.functions.len())
    }

    /// The bodies where the checker and the proof disagree: the function
    /// name, the body index and the reason.
    pub fn disagreements(&self) -> Vec<(&str, usize, &str)> {
        let mut out = Vec::new();
        for f in &self.functions {
            for (k, s) in f.bodies.iter().enumerate() {
                if let Err(u @ Unproved::Disagreement(_)) = s {
                    out.push((f.name.as_str(), k, u.reason()));
                }
            }
        }
        out
    }

    /// The count of bodies with no proof for each reason, the most frequent
    /// first (then in the order of the text).
    pub fn reasons(&self) -> Vec<(String, usize)> {
        let mut m: BTreeMap<String, usize> = BTreeMap::new();
        for s in self.functions.iter().flat_map(|f| &f.bodies) {
            if let Err(u) = s {
                *m.entry(format!("{}: {}", u.kind(), u.reason()))
                    .or_default() += 1;
            }
        }
        let mut v: Vec<(String, usize)> = m.into_iter().collect();
        v.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        v
    }
}

/// The span of the entry node of `f`.
fn entry_span(f: &FnFacts) -> Span {
    f.nodes.first().map_or(Span { lo: 0, hi: 0 }, |n| n.span)
}

/// The proof of a function with one status for all of it.
fn whole(c: &Checked, i: usize, why: Unproved) -> FnProof {
    let b = &c.analysis.bodies[i];
    FnProof {
        index: i,
        name: b.facts.name.clone(),
        unit: b.unit,
        span: entry_span(&b.facts),
        bodies: vec![Err(why)],
    }
}

/// Builds the proof certificate of each function of `c`.
///
/// A program that the `ir` pipeline refuses (W0708) has no checked
/// function, so its coverage is empty. It runs on a large stack
/// ([`weft_sema::on_large_stack`]), as the check does.
pub fn coverage(c: &Checked) -> Coverage {
    weft_sema::on_large_stack(|| coverage_here(c))
}

/// [`coverage`] on the current stack.
fn coverage_here(c: &Checked) -> Coverage {
    let n = c.analysis.bodies.len();
    if c.refused() || c.reports.len() != n {
        return Coverage::default();
    }
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let mut out: Vec<Option<FnProof>> = vec![None; n];
    match comps {
        Err(u) => {
            let why = format!("the IR has no components: {}", u.reason);
            for (i, slot) in out.iter_mut().enumerate() {
                *slot = Some(whole(c, i, Unproved::Outside(why.clone())));
            }
        }
        Ok(comps) => {
            for comp in &comps {
                let i = comp.index;
                let (Some(b), Some(r)) = (c.analysis.bodies.get(i), c.reports.get(i)) else {
                    continue;
                };
                let Some(slot) = out.get_mut(i) else { continue };
                *slot = Some(one(c, i, &b.facts, r, &prog.program, comp));
            }
        }
    }
    let functions = out
        .into_iter()
        .enumerate()
        .map(|(i, p)| {
            p.unwrap_or_else(|| {
                whole(
                    c,
                    i,
                    Unproved::Outside("the function has no IR component".into()),
                )
            })
        })
        .collect();
    Coverage { functions }
}

/// The proof of one function: component `comp`, checked as body `i` with
/// the facts `facts` and the report `r`.
fn one(
    c: &Checked,
    i: usize,
    facts: &FnFacts,
    r: &crate::rules::Report,
    prog: &weft_ir::Program,
    comp: &weft_sema::factgen::Component,
) -> FnProof {
    // The mirror reads the facts of the component, before the prune step of
    // stage C1.4 (`weft_sema::factgen::prune`): the IR tables name their
    // nodes. The checker saw the pruned facts. So the pruned facts of the
    // component must be the facts that the checker saw, else the proof is
    // of other facts.
    let mut pruned = comp.facts.clone();
    weft_sema::factgen::prune::prune(&mut pruned);
    if pruned != *facts {
        return whole(
            c,
            i,
            Unproved::Outside("the checker saw other facts than those of the IR".into()),
        );
    }
    // The gen sets and the W0301 verdict of the checker on the facts that
    // the mirror reads. The prune step keeps the verdict: a different
    // verdict is a disagreement (a bug of the prune step).
    let (gen, full) = match (invalidated_at(&comp.facts), try_check(&comp.facts)) {
        (Ok(g), Ok(r)) => (g, r),
        (Err(e), _) | (_, Err(e)) => return whole(c, i, Unproved::Outside(e.to_string())),
    };
    if full.violations.error.is_empty() != r.violations.error.is_empty() {
        return whole(
            c,
            i,
            Unproved::Disagreement(
                "the W0301 verdict of the checker differs before and after the prune step".into(),
            ),
        );
    }
    let ms = match weft_sema::factgen::embed::mirrors(prog, comp, &gen) {
        Ok(ms) => ms,
        Err(why) => return whole(c, i, Unproved::Outside(why.into())),
    };
    let rejected = !r.violations.error.is_empty();
    let bodies = ms
        .iter()
        .map(|m| {
            let m = m
                .mirror
                .as_ref()
                .map_err(|why| Unproved::Outside((*why).into()))?;
            let errs = embed_errors(m);
            let text = if !errs.is_empty() {
                format!("the embedding check fails: {errs:?}")
            } else if !accepts(m) {
                "the facts of the mirror have a use of an invalid reference".to_string()
            } else {
                return Ok(());
            };
            Err(if rejected {
                Unproved::Rejected(text)
            } else {
                Unproved::Disagreement(text)
            })
        })
        .collect();
    FnProof {
        index: i,
        name: facts.name.clone(),
        unit: c.analysis.bodies[i].unit,
        span: entry_span(facts),
        bodies,
    }
}

/// The W0709 errors of `--require-proof`.
///
/// One error for each function with a body that has no proof. A function that the checker rejects with W0301, and
/// whose mirror fails for that reason, gets no W0709: the W0301 error
/// already rejects it.
pub fn refusals(cov: &Coverage) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for f in &cov.functions {
        // A disagreement first, then a body outside the proof.
        let find = |want: fn(&Unproved) -> bool| {
            f.bodies
                .iter()
                .enumerate()
                .find_map(|(k, s)| s.as_ref().err().filter(|u| want(u)).map(|u| (k, u)))
        };
        let Some((k, u)) = find(|u| matches!(u, Unproved::Disagreement(_)))
            .or_else(|| find(|u| matches!(u, Unproved::Outside(_))))
        else {
            continue;
        };
        let part = if k == 0 {
            "its body".to_string()
        } else {
            format!("its body {k} (a closure or a clause)")
        };
        let msg = match u {
            Unproved::Disagreement(r) => format!(
                "`{}` has no proof of W0301: the checker accepts {part}, but the proof rejects it ({r}). This is a bug of the checker or of the glue",
                f.name
            ),
            _ => format!(
                "`{}` has no proof of W0301: {part} is outside the proof ({})",
                f.name,
                u.reason()
            ),
        };
        let mut d = Diagnostic::error(Code::W0709, msg, f.span);
        d.unit = f.unit;
        out.push(d);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(name: &str, bodies: Vec<Status>) -> FnProof {
        FnProof {
            index: 0,
            name: name.into(),
            unit: 1,
            span: Span { lo: 3, hi: 4 },
            bodies,
        }
    }

    /// A disagreement is a W0709 error of its own text, before a body
    /// outside the proof. A function that the checker rejects gets none.
    #[test]
    fn a_disagreement_gets_a_w0709_that_names_a_bug() {
        let cov = Coverage {
            functions: vec![
                f(
                    "a",
                    vec![
                        Err(Unproved::Outside("x".into())),
                        Err(Unproved::Disagreement("y".into())),
                    ],
                ),
                f("b", vec![Ok(()), Err(Unproved::Rejected("z".into()))]),
                f("c", vec![Ok(())]),
            ],
        };
        assert_eq!(cov.bodies(), (2, 5));
        assert_eq!(cov.functions(), (1, 3));
        assert_eq!(cov.disagreements(), vec![("a", 1, "y")]);
        let ds = refusals(&cov);
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!(ds[0].code, Code::W0709);
        assert_eq!(ds[0].unit, 1);
        assert!(
            ds[0]
                .message
                .contains("body 1 (a closure or a clause), but the proof rejects it (y)")
                && ds[0]
                    .message
                    .contains("a bug of the checker or of the glue"),
            "{}",
            ds[0].message
        );
        assert_eq!(
            cov.reasons(),
            vec![
                ("disagreement: y".to_string(), 1),
                ("outside: x".to_string(), 1),
                ("rejected: z".to_string(), 1)
            ]
        );
    }
}
