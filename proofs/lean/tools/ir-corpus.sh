#!/usr/bin/env bash
# Read the IR of each corpus program into Lean (Track M, stage M1).
#
# For each `.wf` file of tests/programs, examples, crates/weft-interp/tests and
# crates/weft-sema/tests/ir_golden,
# run `weft ir --json` and give the result to `weftir read`. `weftir` checks
# that the Lean reader keeps each field (a round trip) and that each body keeps
# the rules of Weft.IR.Wf. Then `weftir mutate` breaks each program in small
# ways and checks that Weft.IR.Wf rejects each change. A file that `weft` cannot
# load (a syntax error, a module with no file) has no JSON form; the script
# counts it and goes on. Needs cargo and lake.
#
# Usage: proofs/lean/tools/ir-corpus.sh [--why]   (from any directory)
# With `--why`, it also prints why the bodies of the accepted programs are out of
# the scalar fragment (`weftir why`).
set -euo pipefail
why="${1:-}"
root="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$root"
cargo build -q -p weft-cli
(cd proofs/lean && lake build -q weftir)
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
total=0
none=0
: > "$out/accepted.list"
: > "$out/rejected.list"
while IFS= read -r f; do
    total=$((total + 1))
    j="$out/$(echo "$f" | tr '/' '_').json"
    if ! ./target/debug/weft ir --json "$f" > "$j" 2> /dev/null || [ ! -s "$j" ]; then
        # `weft ir` exits 1 for a builder bug report too; keep the JSON if it has one.
        if [ ! -s "$j" ]; then
            none=$((none + 1))
            rm -f "$j"
            continue
        fi
    fi
    if ./target/debug/weft check "$f" > /dev/null 2>&1; then
        echo "$j" >> "$out/accepted.list"
    else
        echo "$j" >> "$out/rejected.list"
    fi
done < <(find tests/programs examples crates/weft-interp/tests crates/weft-sema/tests/ir_golden -name '*.wf' | sort)
echo "corpus: $total files, $none with no JSON form"
proofs/lean/.lake/build/bin/weftir read "$out"/*.json > "$out/read.log" || {
    grep -v ': ok' "$out/read.log" || true
    exit 1
}
echo "weftir: $(grep -c ': ok' "$out/read.log") files read with no loss and well formed (V1-V7, V10, V17)"
proofs/lean/.lake/build/bin/weftir mutate "$out"/*.json
# The value typing (stage M4, `Weft.IR.Typed`): each body passes, and each mutant
# with a wrong local type fails. A known failure is a line of `typed-known.txt`
# (FILE: body bN) with its issue. A known failure that passes is an error too: the
# fix must remove its line. With no file, there is no known failure.
proofs/lean/.lake/build/bin/weftir typed "$out"/*.json > "$out/typed.log" 2> "$out/typed.err" || true
tail -1 "$out/typed.log"
sed -n 's#^.*/\([^/]*\.json\): body \(b[0-9]*\): .*#\1: body \2#p' "$out/typed.err" | sort -u > "$out/typed.got"
known="$(dirname "$0")/typed-known.txt"
{ [ -f "$known" ] && grep -v '^#' "$known" || true; } | sed 's/ *#.*//' | sed '/^$/d' | sort -u > "$out/typed.want"
if ! diff -u "$out/typed.want" "$out/typed.got"; then
    echo "error: the typing failures differ from tools/typed-known.txt (- known, + found)" >&2
    cat "$out/typed.err" >&2
    exit 1
fi
echo "typed: the known failures are the failures ($(wc -l < "$out/typed.want"))"
# The init analysis (stage M5, `Weft.IR.Init`): in each program that the checker
# accepts, each body of the fragment (no partial move) passes. In the programs that
# it rejects, the check finds some reads of a local with no value (it is not vacuous).
xargs proofs/lean/.lake/build/bin/weftir init < "$out/accepted.list" 2> "$out/init.err" || {
    cat "$out/init.err" >&2
    echo "error: a body of an accepted program reads a local with no value" >&2
    exit 1
}
found="$(xargs proofs/lean/.lake/build/bin/weftir init < "$out/rejected.list" 2>&1 | grep -c 'no value' || true)"
if [ "$found" -eq 0 ]; then
    echo "error: the init check finds no read with no value in the rejected programs" >&2
    exit 1
fi
echo "init: in the rejected programs the check finds $found bodies with a read of a local with no value"
# The scalar fragment of stage M5 (`Weft.Safety.bodyFrag`): the bodies where
# `step_at` holds. The count shows that the fragment is not empty.
xargs proofs/lean/.lake/build/bin/weftir frag < "$out/accepted.list"
# The invalidation check of M6 part 1 (`Weft.Safety.invalOk`): each body of the
# accepted programs passes it. A refusal is a precision gap of the Lean check or a
# hole of the checker.
xargs proofs/lean/.lake/build/bin/weftir refs < "$out/accepted.list"
if [ "$why" = "--why" ]; then
    xargs proofs/lean/.lake/build/bin/weftir why < "$out/accepted.list"
fi
