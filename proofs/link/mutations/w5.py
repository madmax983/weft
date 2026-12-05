# DESC: L4 exec: `instr_ok` does not check the moves of a handle (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit("/",1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"""            if !same || bs.kmode.is_some() || !moves_ok(a, moves.as_slice(), bs.lins.as_slice()) {""","""            if !same || bs.kmode.is_some() {""")
