import SlispCompiler.Wasm.Compiler
import Lean

open Lean SlispCompiler SlispCompiler.Wasm

def runtimeText : IO String := do
  return (← IO.FS.readFile "SlispCompiler/Wasm/runtime-core.wat") ++ "\n" ++
    (← IO.FS.readFile "SlispCompiler/Wasm/runtime-io.wat")

def exportFixture (fixture : Fixture) (directory : System.FilePath) (runtime : String) : IO Unit := do
  unless !fixture.name.isEmpty && fixture.name.toList.all
      (fun c => c.isAlphanum || c == '-' || c == '_') do
    throw (IO.userError "unsafe fixture name")
  match setup fixture with
  | .error error => throw (IO.userError s!"{fixture.name}: {repr error}")
  | .ok (source,mutations) =>
    IO.FS.writeFile (directory / (fixture.name++".wat")) (compile source runtime)
    IO.FS.writeFile (directory / (fixture.name++".json"))
      ((metadata fixture source mutations).pretty++"\n")

def main (arguments : List String) : IO UInt32 := do
  try
    let runtime ← runtimeText
    match arguments with
    | ["--batch",requests,directory] =>
      let json ← IO.FS.readFile requests
      let fixtures : List Fixture ← match Json.parse json >>= fromJson? with
        | .ok value => pure value
        | .error error => throw (IO.userError error)
      let mut names : List String := []
      IO.FS.createDirAll directory
      let mut count := 0
      for fixture in fixtures do
        if names.contains fixture.name then throw (IO.userError "duplicate fixture name")
        names := fixture.name::names
        exportFixture fixture directory runtime
        count := count+1
        if count%50 == 0 then IO.println s!"EXPORTED {count}/{fixtures.length} WASM PROGRAMS"; (← IO.getStdout).flush
      IO.println s!"EXPORTED {count} WASM PROGRAMS"
      return 0
    | [input,output] =>
      let text ← IO.FS.readFile input
      match prepare text with
      | .error error => throw (IO.userError s!"compile error: {repr error}")
      | .ok source =>
        IO.FS.writeFile output (compile source runtime)
        IO.FS.writeFile (output++".json")
          ((metadata {name := "program",expression := text} source []).pretty++"\n")
        IO.println s!"Wrote Wasm text to {output}"
        return 0
    | _ => (← IO.getStderr).putStrLn "Usage: WasmMain INPUT.lisp OUTPUT.wat | --batch REQUESTS.json DIRECTORY"; return 2
  catch error =>
    (← IO.getStderr).putStrLn error.toString
    return 1
