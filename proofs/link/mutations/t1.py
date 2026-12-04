# DESC: `temp_errors` accepts a temporary with two `Live` statements (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/ir_temps.rs"
sub(d,f,"        if b.temp[l] && counts[l] != 1 {\n","        if b.temp[l] && counts[l] == 0 {\n")
