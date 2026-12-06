#!/usr/bin/env bash
# The differential test of the Lean machine (Track M, stage M2).
#
# For each corpus program with `fn main`, run it on the interpreter (`weft run`,
# with `--unchecked` for a program that the checker rejects) and on the Lean
# machine (`weftir run`), and compare the printed lines and the end (a normal end
# or a stop). A program that reaches a construct that the Lean machine does not run
# yet (`status: unsupported`) is out of the test; the script counts it by its
# reason. A `status: ub` on a program that the checker accepts is an error: M-SAFE
# says that it cannot occur. On a rejected program, UB can occur; the script
# compares the lines before it.
#
# Both machines run with one worker and a quantum so large that no task yields
# at a loop back edge (`--quantum`): then the tasks switch only at suspension
# points, and the seeded scheduler (`rng.rs`) makes the same choices on both.
# WEFT_DIFF_SEED sets the seed (default 0).
#
# Usage: proofs/lean/tools/diff-run.sh [-v]   (-v: show each program)
set -uo pipefail
root="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$root"
verbose="${1:-}"
seed="${WEFT_DIFF_SEED:-0}"
cargo build -q -p weft-cli || exit 1
(cd proofs/lean && lake build -q weftir) || exit 1
weft=./target/debug/weft
weftir=proofs/lean/.lake/build/bin/weftir
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
same=0; differ=0; ubs=0; rejected=0; total=0; ub_rejected=0
declare -A why
while IFS= read -r f; do
    grep -q '^fn main' "$f" || continue
    # The main file of a package runs as the package (its directory).
    case "$f" in
        */src/main.wf) [ -f "${f%/src/main.wf}/weft.toml" ] && f="${f%/src/main.wf}" ;;
    esac
    total=$((total + 1))
    checked=1
    if ! "$weft" check "$f" > /dev/null 2>&1; then
        rejected=$((rejected + 1)); checked=0
    fi
    "$weft" ir --json "$f" > "$work/p.json" 2> /dev/null || true
    "$weftir" run "$work/p.json" --seed "$seed" --workers 1 --quantum 1000000000 > "$work/lean.out" 2> "$work/lean.err"
    status="$(grep '^status: ' "$work/lean.err" | head -1 | sed 's/^status: //')"
    case "$status" in
        unsupported*|fuel)
            r="${status#unsupported }"
            why["$r"]=$(( ${why["$r"]:-0} + 1 ))
            [ -n "$verbose" ] && echo "out   $f: $status"
            continue ;;
        ub*)
            if [ "$checked" = 1 ]; then
                ubs=$((ubs + 1))
                echo "UB    $f: $status"
                continue
            fi
            ub_rejected=$((ub_rejected + 1)) ;;
    esac
    if [ "$checked" = 1 ]; then
        timeout 60 "$weft" run --seed "$seed" --workers 1 --quantum 1000000000 "$f" > "$work/rust.out" 2> "$work/rust.err"
    else
        timeout 60 "$weft" run --seed "$seed" --workers 1 --quantum 1000000000 --unchecked "$f" > "$work/rust.out" 2> "$work/rust.err"
    fi
    code=$?
    if grep -q '^error: not run:' "$work/rust.err"; then
        # The interpreter does not run a program with a body that has no IR.
        why["the interpreter does not run it (a body with no IR)"]=$(( ${why["the interpreter does not run it (a body with no IR)"]:-0} + 1 ))
        continue
    fi
    lean_ok=1; [ "$status" = "ok" ] || lean_ok=0
    rust_ok=1; [ "$code" -eq 0 ] || rust_ok=0
    # After UB on a rejected program the language gives no meaning, so the
    # interpreter can print more (`<dangling>`): the lines of the Lean
    # machine must be the first lines of the interpreter.
    prefix=0
    if [ "$checked" = 0 ] && [ "${status#ub}" != "$status" ]; then
        n="$(wc -l < "$work/lean.out")"
        head -n "$n" "$work/rust.out" | cmp -s - "$work/lean.out" && prefix=1
    fi
    if [ "$prefix" = 1 ] || { cmp -s "$work/lean.out" "$work/rust.out" && [ "$lean_ok" = "$rust_ok" ]; }; then
        same=$((same + 1))
        [ -n "$verbose" ] && echo "same  $f ($status)"
    else
        differ=$((differ + 1))
        echo "DIFF  $f: lean $status, weft exit $code"
        diff "$work/rust.out" "$work/lean.out" | head -5
    fi
done < <(find tests/programs crates/weft-interp/tests/programs examples -name '*.wf' | sort)
echo "programs with main: $total; rejected by the checker: $rejected"
echo "compared: $((same + differ)); same: $same; different: $differ; ub on accepted programs: $ubs; ub on rejected programs: $ub_rejected"
echo "out of the fragment of the Lean machine:"
for r in "${!why[@]}"; do echo "  ${why[$r]}  $r"; done | sort -rn
[ "$differ" -eq 0 ] && [ "$ubs" -eq 0 ]
