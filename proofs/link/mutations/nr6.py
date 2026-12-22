# DESC: `instr_ok` (exec): a once perform through any capability of a near block needs no abort rule.
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/eff_embed.rs"
sub(d,f,"OpMode::Once if sig.near && *cap + 1 == sig.caps.len() => true,","OpMode::Once if sig.near => true,")
