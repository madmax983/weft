#!/usr/bin/env bash
# Check that the link crate uses the definitions of the developments it links.
#
# The link crate includes the source files with `#[path = ...]` (see
# src/lib.rs). It does not copy them. This script fails if:
#
# 1. src/lib.rs and src/effects/mod.rs do not include exactly the files in
#    EXPECTED, an include
#    has a form that this script cannot read, an included file does not
#    exist, or its home crate does not declare it as a module (then the link
#    would use a file that its home does not verify). A declaration under a
#    `#[cfg ...]` attribute does not count;
# 2. an own file of the link crate defines an item with the name of an item
#    of an included file, at any indentation and with any visibility (a
#    shadow copy can drift from its source);
# 3. a verbatim copy differs from its source. A verbatim copy is a block
#    between the lines `// COPY OF <path from proofs/link>: <item>` and
#    `// END COPY`. The block must be identical to the item in that file.
set -euo pipefail
cd "$(dirname "$0")"

# The files that the link is about, relative to src/.
EXPECTED=(
    ../../../crates/weft-verified/src/places.rs
    ../../../crates/weft-verified/src/dataflow.rs
    ../../../crates/weft-verified/src/lifecycle.rs
    ../../../crates/weft-verified/src/tasks.rs
    ../../../crates/weft-verified/src/task_conflict.rs
    ../../../crates/weft-verified/src/window.rs
    ../../../crates/weft-verified/src/factgen.rs
    ../../../crates/weft-verified/src/ir_wf.rs
    ../../../crates/weft-verified/src/ir_cells.rs
    ../../../crates/weft-verified/src/ir_temps.rs
    ../../../crates/weft-verified/src/ir_embed.rs
    ../../../crates/weft-verified/src/ir_rc.rs
    ../../../crates/weft-verified/src/ir_refine.rs
    ../../../crates/weft-verified/src/ir_held.rs
    ../../../crates/weft-verified/src/flows.rs
    ../../../crates/weft-verified/src/flows_linear.rs
    ../../../crates/weft-verified/src/flows_multi.rs
    ../../../crates/weft-verified/src/flows_moves.rs
    ../../../crates/weft-verified/src/w0301.rs
    ../../../crates/weft-verified/src/w0301_search.rs
    ../../../crates/weft-verified/src/glue.rs
    ../../../crates/weft-verified/src/copies.rs
    ../../../crates/weft-verified/src/summary_check.rs
    ../../../crates/weft-verified/src/ids.rs
    ../../../crates/weft-verified/src/tables.rs
    ../../../crates/weft-verified/src/verdict.rs
    ../../../crates/weft-verified/src/pair_index.rs
    ../../../crates/weft-verified/src/sorted.rs
    ../../../crates/weft-verified/src/sig_rules.rs
    ../../../crates/weft-verified/src/task_modes.rs
    ../../borrowing/src/model.rs
    ../../borrowing/src/soundness.rs
    ../../borrowing/src/cfg.rs
    ../../borrowing/src/multi.rs
    ../../borrowing/src/rc.rs
    ../../borrowing/src/layout.rs
    ../../borrowing/src/layout_proof.rs
    ../../borrowing/src/layout_examples.rs
    ../../borrowing/src/tasks.rs
    ../../borrowing/src/tasks_cfg.rs
    ../../../crates/weft-verified/src/eff_embed.rs
    ../../../crates/weft-verified/src/eff_refine.rs
    ../../../crates/weft-verified/src/eff_rows.rs
    ../../../crates/weft-verified/src/eff_names.rs
    ../../../crates/weft-verified/src/eff_sites.rs
    ../../../crates/weft-verified/src/eff_escape.rs
    ../../../crates/weft-verified/src/kont_late.rs
    ../../borrowing/src/modular.rs
    ../../effects/src/model.rs
    ../../effects/src/checker.rs
    ../../effects/src/scope.rs
    ../../effects/src/scope_steps.rs
    ../../effects/src/lexical.rs
    ../../effects/src/own.rs
    ../../effects/src/own_steps.rs
    ../../effects/src/safety.rs
    ../../effects/src/progress.rs
    ../../effects/src/made_site.rs
    ../../effects/src/per_op.rs
)

# The files that hold the includes, and the directory (relative to src/) to
# which the paths of each one are relative.
INCLUDERS=(lib.rs:. effects/mod.rs:effects)

fail=0
included=()

# 1. The includes.
raw=0
rels=()
for inc in "${INCLUDERS[@]}"; do
    f="src/${inc%%:*}"
    base="${inc#*:}"
    n="$(grep -cE '^[[:space:]]*#!?\[[[:space:]]*path' "$f" || true)"
    raw=$((raw + n))
    while IFS= read -r p; do
        # Make the path relative to src/.
        rels+=("$(realpath -m --relative-to=src "src/$base/$p")")
    done < <(sed -nE 's/^[[:space:]]*#\[[[:space:]]*path[[:space:]]*=[[:space:]]*"([^"]+)"[[:space:]]*\][[:space:]]*$/\1/p' "$f")
done
if [ "${#rels[@]}" -ne "$raw" ]; then
    echo "FAIL: the include files have $raw path attributes, but only ${#rels[@]} have the form #[path = \"...\"] on a line of their own"
    fail=1
fi
if [ "$(printf '%s\n' "${rels[@]}" | sort)" != "$(printf '%s\n' "${EXPECTED[@]}" | sort)" ]; then
    echo "FAIL: the includes of src/lib.rs and src/effects/mod.rs are not the expected files:"
    diff <(printf '%s\n' "${EXPECTED[@]}" | sort) <(printf '%s\n' "${rels[@]}" | sort) | sed 's/^/    /' || true
    fail=1
fi
for rel in "${rels[@]}"; do
    file="src/$rel"
    if [ ! -f "$file" ]; then
        echo "FAIL: included file $file does not exist"
        fail=1
        continue
    fi
    home="$(dirname "$file")/lib.rs"
    stem="$(basename "$file" .rs)"
    # The declaration must be at column 0, and the attribute lines and doc
    # comments directly above it must not hold `cfg`.
    if [ ! -f "$home" ] || ! awk -v stem="$stem" '
        /^[[:space:]]*(#\[|\/\/\/)/ { attrs = attrs $0 "\n"; next }
        $0 ~ ("^pub mod " stem ";") { if (attrs !~ /cfg/) ok = 1; attrs = ""; next }
        { attrs = "" }
        END { exit ok ? 0 : 1 }
    ' "$home"; then
        echo "FAIL: $home does not declare 'pub mod ${stem};' without a cfg attribute"
        fail=1
    fi
    included+=("$file")
done

if [ "${#included[@]}" -eq 0 ]; then
    echo "FAIL: src/lib.rs includes no source file"
    exit 1
fi

# The item pattern: any indentation, any visibility, the Verus modes.
ITEM='^[[:space:]]*(pub(\([^)]*\))?[[:space:]]+)?((open|closed|uninterp)[[:space:]]+)?(broadcast[[:space:]]+)?((spec|proof|exec)(\([a-z]+\))?[[:space:]]+)?(const[[:space:]]+)?(fn|struct|enum|type|trait|const|static|union)[[:space:]]+'

# The names of the items of some files.
item_names() {
    { grep -hoE "${ITEM}[A-Za-z_][A-Za-z0-9_]*" "$@" || true; } | awk '{ print $NF }' | sort -u
}

# 2. No shadow copies. An item in a marked copy block is not a shadow copy:
# check 3 compares it with its source.
mapfile -t own < <(find src -name '*.rs' | sort)
marked="$(sed -nE 's/^\/\/ COPY OF [^:]+: ([A-Za-z_][A-Za-z0-9_]*)$/\1/p' "${own[@]}" | sort -u)"
dups="$(comm -12 <(item_names "${included[@]}") <(item_names "${own[@]}") | comm -23 - <(echo "$marked"))"
if [ -n "$dups" ]; then
    echo "FAIL: the link crate defines items that an included file defines:"
    echo "$dups" | sed 's/^/    /'
    fail=1
fi

# The text of item NAME in FILE: its doc comments and attributes, then the
# item up to a closing brace in column 0 (or a line that ends with `;`).
extract_item() {
    awk -v name="$2" -v item="$ITEM" '
        BEGIN { pat = item name "([^A-Za-z0-9_]|$)" }
        found { print; if ($0 == "}") exit; next }
        /^(\/\/\/|#\[)/ { buf = buf $0 "\n"; next }
        $0 ~ pat { found = 1; printf "%s", buf; print; if ($0 ~ /;[[:space:]]*$/) exit; next }
        { buf = "" }
    ' "$1"
}

# 3. Verbatim copies.
copies=0
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for f in "${own[@]}"; do
    awk -v dir="$tmp" '
        /^\/\/ COPY OF / { n++; out = dir "/block" n; hdr = substr($0, 12); print hdr > (dir "/head" n); next }
        /^\/\/ END COPY/ { out = ""; next }
        out != "" { print > out }
    ' "$f"
    for head in "$tmp"/head*; do
        [ -e "$head" ] || continue
        n="${head##*/head}"
        spec="$(cat "$head")"
        src="${spec%%: *}"
        item="${spec#*: }"
        copies=$((copies + 1))
        if [ ! -f "$src" ]; then
            echo "FAIL: $f: copy of $item names a missing file $src"
            fail=1
        elif ! diff -u <(extract_item "$src" "$item") "$tmp/block$n" > "$tmp/diff"; then
            echo "FAIL: $f: the copy of $item differs from $src:"
            sed 's/^/    /' "$tmp/diff"
            fail=1
        fi
        rm -f "$head" "$tmp/block$n"
    done
done

if [ "$fail" -ne 0 ]; then
    exit 1
fi
echo "check-copies: ${#included[@]} included source files, no shadow copies, $copies verbatim copies identical"
