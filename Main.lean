import Lean
import SlispCompiler

open SlispCompiler Lean

def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let [inputPath,outputPath] := args
    | stderr.putStrLn "Usage: slispc INPUT.lisp OUTPUT.bin"; return 2
  let text ← IO.FS.readFile inputPath
  match parse text >>= compile with
  | .error error => stderr.putStrLn s!"compile error: {repr error}"; return 1
  | .ok image =>
    IO.FS.writeBinFile outputPath (ByteArray.mk (image.code.map (fun b => UInt8.ofNat b.toNat)).toArray)
    let data := image.dataBytes.map fun (offset,b) =>
      Lean.Json.mkObj [("offset",toJson offset),("byte",toJson b.toNat)]
    let metadata := Lean.Json.mkObj [
      ("segment",toJson image.layout.segment), ("entry",toJson image.entry),
      ("code_start",toJson image.layout.codeStart), ("code_bytes",toJson image.code.length),
      ("exit",toJson image.exit), ("heap_error",toJson image.heapError),
      ("stack_error",toJson image.stackError), ("type_error",toJson image.typeError),
      ("unbound_error",toJson image.unboundError), ("unmatched_error",toJson image.unmatchedError),
      ("initial_cx",toJson (pointerWord (.cell image.initialHeap.size))),
      ("initial_dx",toJson (pointerWord image.initialEnvironment)),
      ("initial_sp",toJson image.layout.stackTop), ("data",toJson data)]
    IO.FS.writeFile (outputPath ++ ".json") (metadata.pretty ++ "\n")
    stdout.putStrLn s!"Wrote {image.code.length} code bytes and loader metadata to {outputPath}"
    return 0
