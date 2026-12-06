#!/usr/bin/env bash
# The third checker of Track M, stage M3: the Lean Datalog evaluator against the
# spec runner (`weft-datalog`) on the facts of each corpus program.
#
# For each corpus program, `weft facts --model` prints the facts of each body and
# the tuples that `spec/weft.dl` derives on them. `weftir spec` runs the Lean
# evaluator (proved to compute the stratified model, `Weft.Spec.eval_correct`)
# with the generated rules (`Weft/Spec/Gen.lean`) on the same facts, and compares
# each derived relation. The checker (`weft-check`) agrees with the spec runner by
# the agreement tests of the corpus (`weft agree`), so the three agree.
#
# Usage: proofs/lean/tools/spec-agree.sh
set -uo pipefail
root="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$root"
cargo build -q -p weft-cli || exit 1
(cd proofs/lean && lake build -q weftir) || exit 1
weft=./target/debug/weft
weftir=proofs/lean/.lake/build/bin/weftir
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
n=0; none=0
while IFS= read -r f; do
    n=$((n + 1))
    out="$work/$n.facts"
    "$weft" facts --model "$f" > "$out" 2> /dev/null || true
    # A program that does not parse or that the checker refuses has no facts.
    grep -q '^// facts of' "$out" || { none=$((none + 1)); rm -f "$out"; }
done < <(find tests/programs examples crates/weft-interp/tests crates/weft-sema/tests/ir_golden -name '*.wf' | sort)
echo "programs: $n; with no facts: $none"
"$weftir" spec "$work"/*.facts
