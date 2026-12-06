"""Check that proofs/lean/Weft/IR/Syntax.lean copies the IR types of crates/weft-ir.

For each `inductive` of the Lean file, the Rust enum of the same name must have
the same variants in the same order. For each `structure`, the Rust struct of the
same name must have the same fields in the same order (without `origin`, which the
JSON form does not hold). The Lean-only structures `Tys` and `Doc` are the views of
`crates/weft-ir/src/json.rs`.

Usage: python3 -I proofs/lean/tools/check_syntax.py   (from the repository root)
"""
import glob
import re
import sys

LEAN_ONLY = {"Tys", "Doc"}

rust_enums, rust_structs = {}, {}
for f in sorted(glob.glob("crates/weft-ir/src/*.rs")):
    s = open(f, encoding="utf-8").read()
    for m in re.finditer(r"pub enum (\w+) \{(.*?)\n\}", s, re.S):
        rust_enums[m.group(1)] = re.findall(r"^    ([A-Z]\w*)\b", m.group(2), re.M)
    for m in re.finditer(r"pub struct (\w+) \{(.*?)\n\}", s, re.S):
        fields = re.findall(r"^    (?:pub )?(\w+):", m.group(2), re.M)
        rust_structs[m.group(1)] = [x for x in fields if x != "origin"]

s = open("proofs/lean/Weft/IR/Syntax.lean", encoding="utf-8").read()
bad = []
n = 0
for m in re.finditer(r"inductive (\w+) where\n(.*?)\n  deriving", s, re.S):
    n += 1
    lean = re.findall(r"\|\s*([A-Z]\w*)", m.group(2))
    rust = rust_enums.get(m.group(1))
    if rust is None:
        bad.append(f"{m.group(1)}: no Rust enum")
    elif rust != lean:
        bad.append(f"{m.group(1)}: Rust {rust}, Lean {lean}")
for m in re.finditer(r"structure (\w+) where\n(.*?)\n  deriving", s, re.S):
    n += 1
    if m.group(1) in LEAN_ONLY:
        continue
    lean = [x.strip("«»") for x in re.findall(r"^  («?\w+»?) :", m.group(2), re.M)]
    rust = rust_structs.get(m.group(1))
    if rust is None:
        bad.append(f"{m.group(1)}: no Rust struct")
    elif rust != lean:
        bad.append(f"{m.group(1)}: Rust {rust}, Lean {lean}")
if bad:
    sys.exit("error: Weft/IR/Syntax.lean differs from crates/weft-ir:\n" + "\n".join(bad))
print(f"{n} Lean types agree with crates/weft-ir")
