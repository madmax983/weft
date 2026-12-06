#!/usr/bin/env bash
# `FactsOf` on the corpus (Track M, stage M4 part 2).
#
# For each corpus program, `weft facts --frame` prints the IR that the facts are
# of, and the facts and the frame of each component. `weftir factsof` checks the
# templates of `Weft.Facts.FactsOf` on each component (the decision procedure is
# `missing`, proved by `missing_eq_nil_iff`). It fails if a requirement is
# missing, or if a program has requirements but the check finds the loss of no
# fact of it (`drop_found`).
#
# Usage: proofs/lean/tools/facts-of.sh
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
    out="$work/$(echo "$f" | tr '/' '_').frame"
    "$weft" facts --frame "$f" > "$out" 2> /dev/null || true
    # A program that does not parse or that the facts do not model has no frame.
    grep -q '^// facts of' "$out" || { none=$((none + 1)); rm -f "$out"; }
done < <(find tests/programs examples crates/weft-interp/tests crates/weft-sema/tests/ir_golden -name '*.wf' | sort)
echo "programs: $n; with no frame: $none"
"$weftir" factsof "$work"/*.frame
