import Lean
import SlispCompiler

open SlispCompiler Lean

def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let [inputPath,outputPath] := args
    | stderr.putStrLn "Usage: slispc INPUT.lisp OUTPUT.bin"; return 2
  let text ← IO.FS.readFile inputPath
  match parse text >>= (fun p => compile p) with
  | .error error => stderr.putStrLn s!"compile error: {repr error}"; return 1
  | .ok image =>
    writeImage image outputPath
    stdout.putStrLn s!"Wrote {image.code.length} code bytes and loader metadata to {outputPath}"
    return 0
