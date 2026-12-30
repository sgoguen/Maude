/-
  Runs documents through the browser entry points, natively:
  `webtest LIBRARY FILE ...` prints one line of JSON for each item.
-/
import Maude.Web
open Maude.Web

partial def items (act : String → IO Unit) : IO Nat := do
  let j ← stepJson
  if j.isEmpty then return 0
  act j
  return (← items act) + 1

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let err ← IO.getStderr
  let lib :: files := args | err.putStrLn "usage: webtest LIBRARY FILE ..."; return 1
  for f in ["prelude.maude", "model-checker.maude"] do addFile f (← IO.FS.readFile (System.FilePath.mk lib / f))
  init
  let mut bad := 0
  for f in files do
    let src ← IO.FS.readFile f
    let _ ← setSource src
    let mut all := #[]
    let ref ← IO.mkRef all
    let n ← items fun j => do ref.modify (·.push j); out.putStrLn j
    all ← ref.get
    -- editing the end keeps what came before; results must be those of a fresh run
    let lines := src.splitOn "\n"
    let _ ← setSource ("\n".intercalate (lines.take (lines.length * 2 / 3)))
    let _ ← items fun _ => pure ()
    let kept ← setSource src
    let ref ← IO.mkRef #[]
    let _ ← items fun j => ref.modify (·.push j)
    let same := (← ref.get) == all
    if !same then bad := bad + 1
    err.putStrLn s!"{f}: {n} items, {kept} kept after an edit, {if same then "same results" else "DIFFERENT RESULTS"}"
  return if bad == 0 then 0 else 1
