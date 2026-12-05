/-
`weftir`: the command line tool of Track M.

  weftir read FILE...   read each JSON file of `weft ir --json`; check that the
                        reader keeps each field (a round trip)
-/
import Weft

open Weft.IR

def readOne (path : String) : IO Bool := do
  let text ← IO.FS.readFile path
  match Json.roundTrip text with
  | .ok d =>
    IO.println s!"{path}: ok, {d.program.bodies.size} bodies, {Json.blockCount d.program} blocks"
    return true
  | .error e =>
    IO.eprintln s!"{path}: error: {e}"
    return false

def main (args : List String) : IO UInt32 := do
  match args with
  | "read" :: files@(_ :: _) =>
    let mut bad := 0
    for f in files do
      unless (← readOne f) do bad := bad + 1
    if bad == 0 then return 0
    IO.eprintln s!"{bad} of {files.length} files failed"
    return 1
  | _ =>
    IO.eprintln "usage: weftir read FILE..."
    return 2
