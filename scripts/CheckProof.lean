import Lean

/- A command-line driver, not a proof tactic. Build imports with the project's
   pinned Lake toolchain, re-elaborate the actual entry source, then print the
   selected declaration's type and axioms. No kernel or trust options are changed.
   Work aided by Muse Spark and Codex. -/

private def safeName (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '.' || c == '_')

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def checkedProcess (project : System.FilePath) (args : Array String) : IO String := do
  let pin ← IO.FS.readFile (project / "lean-toolchain")
  let selected := String.ofList (pin.toList.filter (fun c => !c.isWhitespace))
  let output ← IO.Process.output
    {cmd := "elan", args := #["run", selected, "lake"] ++ args, cwd := some project}
  if output.exitCode != 0 then
    IO.eprint output.stdout
    IO.eprint output.stderr
    throw <| IO.userError s!"Lake command failed with exit code {output.exitCode}"
  if containsText (output.stdout ++ output.stderr) "sorryAx" then
    throw <| IO.userError "The checked entry depends on sorryAx"
  return output.stdout

private def checkAxioms (output : String) : IO Unit := do
  let parts := output.splitOn "depends on axioms:"
  if parts.length > 1 then
    let tail := parts.getLast!
    let inside := ((tail.splitOn "[").drop 1).head!
    let names := (inside.splitOn "]").head!.splitOn ","
    for name in names do
      let cleaned := name.toList.filter (fun c => !c.isWhitespace) |> String.ofList
      unless ["propext", "Classical.choice", "Quot.sound"].contains cleaned do
        throw <| IO.userError s!"Nonstandard axiom: {cleaned}"
  else unless containsText output "does not depend on any axioms" do
    throw <| IO.userError "No axiom report was returned for the selected declaration"

def main (args : List String) : IO UInt32 := do
  try
    let [projectName, moduleName, declaration] := args
      | throw <| IO.userError "Usage: lean --run scripts/CheckProof.lean PROJECT MODULE DECLARATION"
    unless ["root", "sLispCompiler", "wasm-interpreter-proof"].contains projectName do
      throw <| IO.userError "Unknown proof project"
    unless safeName moduleName && safeName declaration do
      throw <| IO.userError "Invalid module or declaration name"
    let project : System.FilePath := if projectName == "root" then "." else projectName
    let entry := moduleName.replace "." "/" ++ ".lean"
    unless ← (project / entry).pathExists do
      throw <| IO.userError s!"Missing entry source: {project / entry}"
    let pin ← IO.FS.readFile (project / "lean-toolchain")
    let release := (pin.splitOn ":").getLast!
    let version := String.ofList ((release.toList.filter (fun c => !c.isWhitespace)).drop 1)
    let actual ← checkedProcess project #["env", "lean", "--version"]
    unless containsText actual ("version " ++ version ++ ",") do
      throw <| IO.userError s!"Wrong toolchain for {project}: expected {version}, got {actual}"
    IO.print actual
    IO.println s!"Preparing {moduleName} with the project's pinned Lake toolchain..."
    let _ ← checkedProcess project #["--no-cache", "--rehash", "build", moduleName]
    IO.println s!"Rechecking source: {project / entry}"
    let _ ← checkedProcess project #["env", "lean", entry]
    let auditDir := project / ".lake" / "proof-check"
    IO.FS.createDirAll auditDir
    let auditName := moduleName ++ ".lean"
    IO.FS.writeFile (auditDir / auditName)
      s!"import {moduleName}\n#check {declaration}\n#print axioms {declaration}\n"
    let output ← checkedProcess project #["env", "lean", ".lake/proof-check/" ++ auditName]
    checkAxioms output
    IO.print output
    IO.println "PASS: entry source rechecked; declaration found; standard axioms only."
    return 0
  catch error =>
    IO.eprintln s!"FAIL: {error}"
    return 1
