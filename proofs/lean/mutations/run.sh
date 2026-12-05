#!/usr/bin/env bash
# Run the mutation tests of the Lean proofs (ADR 0008, ADR 0018). Needs `lake`
# and `python3`.
#
# Each mutation is a script NAME.py in this directory. Line 1 is
# `# DESC: <what it changes>`. Line 2 is `# EXPECT: <text>`: text that the output
# of `verify.sh` must contain when it fails. Line 3 can be `# ENV: NAME=VALUE`
# for `verify.sh` (for example `WEFT_LEAN_NO_SCAN=1`, so that the row tests the
# axiom check and not the word scan). The script changes a copy of the project.
# A row passes only if `verify.sh` fails on the copy and its output has the
# expected text.
#
# Usage: mutations/run.sh [NAME...]    (no NAME: all mutations)
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
proj="$(cd "$here/.." && pwd)"

names=("$@")
if [ "${#names[@]}" -eq 0 ]; then
    for f in "$here"/*.py; do
        names+=("$(basename "$f" .py)")
    done
fi

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
caught=0
bad=0
for n in "${names[@]}"; do
    d="$work/$n"
    mkdir -p "$d"
    # Copy the sources and the build of the base, so that a row rebuilds only
    # the files that it changes.
    (cd "$proj" && tar --exclude=./mutations -cf - .) | (cd "$d" && tar -xf -)
    desc="$(sed -n '1s/^# DESC: //p' "$here/$n.py")"
    want="$(sed -n '2s/^# EXPECT: //p' "$here/$n.py")"
    envl="$(sed -n '3s/^# ENV: //p' "$here/$n.py")"
    if ! python3 -I -B "$here/$n.py" "$d" > "$d/patch.log" 2>&1; then
        echo "$n: PATCH DOES NOT APPLY: $(cat "$d/patch.log")"
        bad=$((bad + 1))
        continue
    fi
    if [ -n "$envl" ]; then
        out="$(cd "$d" && env "$envl" ./verify.sh 2>&1)"
    else
        out="$(cd "$d" && ./verify.sh 2>&1)"
    fi
    code=$?
    if [ "$code" -ne 0 ] && grep -qF -- "$want" <<< "$out"; then
        echo "$n: caught ($desc)"
        caught=$((caught + 1))
    else
        echo "$n: NOT CAUGHT ($desc): exit $code, want \"$want\""
        tail -20 <<< "$out"
        bad=$((bad + 1))
    fi
done
echo "mutations: $caught caught, $bad not caught"
[ "$bad" -eq 0 ]
