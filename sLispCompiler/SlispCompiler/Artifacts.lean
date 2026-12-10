import SlispCompiler.Machine
import Lean

namespace SlispCompiler
open Lean

def imageMetadata (image : Image) : Json :=
  Json.mkObj [
    ("segment",toJson image.layout.segment), ("entry",toJson image.entry),
    ("code_segment",toJson image.executionSegment),
    ("full_assembly",toJson image.fullAssembly),
    ("runtime_code",toJson (image.runtimeCode.map fun (offset,b) =>
      Json.mkObj [("offset",toJson offset),("byte",toJson b.toNat)])),
    ("code_start",toJson image.layout.codeStart), ("code_bytes",toJson image.code.length),
    ("exit",toJson image.exit), ("heap_error",toJson image.heapError),
    ("stack_error",toJson image.stackError),
    ("symbol_error",toJson image.symbolError),
    ("type_error",if image.fullAssembly then Json.null else toJson image.typeError),
    ("unbound_error",if image.fullAssembly then Json.null else toJson image.unboundError),
    ("unmatched_error",if image.fullAssembly then Json.null else toJson image.unmatchedError),
    ("initial_cx",toJson (pointerWord (.cell image.initialHeap.size))),
    ("initial_dx",toJson (pointerWord image.initialEnvironment)),
    ("initial_sp",toJson image.layout.stackTop),
    ("source_root",toJson (pointerWord image.sourceRoot)),
    ("symbols",toJson (image.symbols.map fun (offset,name) =>
      Json.mkObj [("offset",toJson offset),("name",toJson name)])),
    ("data",toJson (image.dataBytes.map fun (offset,b) =>
      Json.mkObj [("offset",toJson offset),("byte",toJson b.toNat)]))]

def writeImage (image : Image) (outputPath : String) : IO Unit := do
  IO.FS.writeBinFile outputPath (ByteArray.mk (image.code.map (fun b => UInt8.ofNat b.toNat)).toArray)
  IO.FS.writeFile (outputPath ++ ".json") ((imageMetadata image).pretty ++ "\n")

end SlispCompiler
