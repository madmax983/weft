#!/usr/bin/env bash
# Check the Lean proofs of Track M (ADR 0018). Needs `lake` on PATH (elan).
#
# 1. The semantics (`Weft/Sem`) has no `partial def` and no `repeat` or `while`
#    loop: a proof must unfold it. (This text check comes first: such a loop also
#    breaks the build of the proofs, and the error must name the loop.)
# 2. `lake build --wfail`: each file compiles with no error and no warning.
# 3. The sources have no `sorry`, `admit`, `native_decide`, `implemented_by`,
#    `unsafe` and no `axiom` declaration.
# 4. Each theorem of THEOREMS depends only on `propext`, `Quot.sound` and
#    `Classical.choice` (`#print axioms`).
set -euo pipefail
cd "$(dirname "$0")"

if ! command -v lake > /dev/null; then
    echo "error: lake is not on PATH (install elan, see proofs/lean/README.md)" >&2
    exit 1
fi

echo "== total semantics"
# A proof can not unfold a `partial def`: the machine must be total (M5).
bad="$(grep -rnE '^[[:space:]]*(private[[:space:]]+)?partial[[:space:]]+def' Weft/Sem || true)"
if [ -n "$bad" ]; then
    echo "error: a partial def in the semantics (Weft/Sem):" >&2
    echo "$bad" >&2
    exit 1
fi
# `repeat` and `while` loops use `repeatM`, which a proof can not unfold either.
# Use `for _ in [0:n]` with a bound.
bad="$(grep -rnE '^[[:space:]]*(repeat|while)([[:space:]]|$)' Weft/Sem || true)"
if [ -n "$bad" ]; then
    echo "error: a repeat or while loop in the semantics (Weft/Sem):" >&2
    echo "$bad" >&2
    exit 1
fi

echo "== lake build"
lake build --wfail

if [ "${WEFT_LEAN_NO_SCAN:-}" = 1 ]; then
    echo "== forbidden words: skipped (WEFT_LEAN_NO_SCAN, a mutation row)"
else
    echo "== forbidden words"
    bad="$(grep -rnE '\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]' \
        --include='*.lean' Weft Weft.lean || true)"
    if [ -n "$bad" ]; then
        echo "error: forbidden words in the Lean sources:" >&2
        echo "$bad" >&2
        exit 1
    fi
fi

echo "== axioms"
names=()
while IFS= read -r line; do
    case "$line" in ''|'#'*) ;; *) names+=("$line") ;; esac
done < THEOREMS
if [ "${#names[@]}" -eq 0 ]; then
    echo "error: THEOREMS lists no theorem" >&2
    exit 1
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
{
    echo "import Weft"
    for n in "${names[@]}"; do echo "#print axioms $n"; done
} > "$tmp/Axioms.lean"
out="$(lake env lean "$tmp/Axioms.lean" 2>&1)" || {
    echo "$out" >&2
    echo "error: the axiom check did not run" >&2
    exit 1
}
python3 -I - "$out" "${#names[@]}" <<'PY'
import re, sys
out, want = sys.argv[1], int(sys.argv[2])
allowed = {"propext", "Quot.sound", "Classical.choice"}
seen, bad = 0, []
for m in re.finditer(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", out):
    seen += 1
    used = {a.strip() for a in (m.group(3) or "").split(",") if a.strip()}
    if used - allowed:
        bad.append(f"{m.group(1)}: {sorted(used - allowed)}")
if seen != want:
    print(out)
    sys.exit(f"error: {seen} axiom reports for {want} theorems")
if bad:
    sys.exit("error: theorems with other axioms:\n" + "\n".join(bad))
print(f"{seen} theorems, axioms ok")
PY
echo "== proofs/lean ok"
