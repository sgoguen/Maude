import Maude

open Maude

/-- Directories searched for `prelude.maude` and `load`ed files. -/
def libraryPath : IO (Array System.FilePath) := do
  let env := ((← IO.getEnv "MAUDE_LIB").getD "").splitOn ":" |>.filter (· != "")
  let exe ← IO.appPath
  -- the original library, seen from `lean/.lake/build/bin`
  let near := ((exe.parent.getD ".") / ".." / ".." / ".." / ".." / "src" / "Main")
  return (env.map System.FilePath.mk ++ [near]).toArray

def usage : String := "usage: maude [-no-prelude] [-no-banner] [-interactive] [FILE ...]
With no files, or after them, commands are read from standard input."

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-help" then
    IO.println usage
    return 0
  -- matching and reduction are recursive: run again with a larger stack
  if (← IO.getEnv "MAUDE_LEAN_CHILD").isNone then
    let exe ← IO.appPath
    let child ← IO.Process.spawn {
      cmd := "/bin/sh"
      args := #["-c", "ulimit -s unlimited 2>/dev/null || ulimit -s $(ulimit -H -s) 2>/dev/null; exec \"$0\" \"$@\"", exe.toString] ++ args.toArray
      env := #[("MAUDE_LEAN_CHILD", some "1")] }
    return ← child.wait
  let files := args.filter fun a => !a.startsWith "-"
  let lib ← libraryPath
  let interactive := args.contains "-interactive" || (← (← IO.getStdin).isTty)
  let r : Repl := { w := ← IO.mkRef {}, lib, interactive }
  if !args.contains "-no-prelude" then
    match ← r.findFile "." "prelude" with
    | some p => r.run (← Reader.ofFile p) true
    | none => IO.eprintln "Warning: cannot find prelude.maude; set MAUDE_LIB"
  if interactive && !args.contains "-no-banner" then
    IO.println "Core Maude in Lean. End commands with a period; `quit` leaves."
  for f in files do
    match ← r.findFile "." f with
    | some p => r.run (← Reader.ofFile p)
    | none => IO.eprintln s!"Warning: unable to locate file: {f}"
  let stdin ← IO.getStdin
  let src ← if interactive then
      Reader.make (do
        let l ← stdin.getLine
        return if l.isEmpty then none else some (fromBytes l.toUTF8)) "." "<standard input>"
    else do
      let mut all := ByteArray.empty
      repeat
        let b ← stdin.read 65536
        if b.isEmpty then break
        all := all ++ b
      let lines := ((fromBytes all).splitOn "\n").toArray
      let n ← IO.mkRef 0
      Reader.make (do let i ← n.modifyGet fun i => (i, i+1); return lines[i]?) "." "<standard input>"
  r.run src
  say "Bye.\n"
  (← IO.getStdout).flush
  return 0
