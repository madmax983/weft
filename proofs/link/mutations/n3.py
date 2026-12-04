# DESC: `task_conflicts` checks only the nodes where the task is not active (exec only).
import sys; sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from _lib import sub
d=sys.argv[1]; f="crates/weft-verified/src/task_conflict.rs"
sub(d,f,"        if active[i] {\n            let hit = node_conflict(","        if !active[i] {\n            let hit = node_conflict(")
