import SlispCompiler.FullCompiler
import SlispCompiler.Artifacts
import Lean

namespace SlispCompiler.FuzzExport
open Lean

structure Case where
  name : String
  expression : String
  input : String
  result : Option String
  deriving FromJson

def run (args : List String) : IO Unit := do
  let [path,directory] := args | throw (IO.userError "usage: FuzzExport CASES.json DIRECTORY")
  let cases : List Case ← match Json.parse (← IO.FS.readFile path) >>= fromJson? with
    | .ok cases => pure cases
    | .error error => throw (IO.userError error)
  IO.FS.createDirAll directory
  for fixture in cases do
    let image ← match Full.compile fixture.expression with
      | .ok image => pure image
      | .error error => throw (IO.userError s!"{fixture.name}: {repr error}; {fixture.expression}")
    writeImage image s!"{directory}/{fixture.name}.bin"
  IO.println s!"EXPORTED {cases.length} CURRENT COMPILER FUZZ IMAGES"

end SlispCompiler.FuzzExport

def main (args : List String) : IO Unit := SlispCompiler.FuzzExport.run args
