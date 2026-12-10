import SlispCompiler.Frontend
import SlispCompiler.Machine

namespace SlispCompiler
open SectorLisp

/-- Load a canonical Sector Lisp expression without the compiler's subset
    frontend. This supports full-language baseline tests independently of
    whether native code generation supports a form yet. -/
def rawSourceImage (text : String) : Result Image := do
  let tokens ← tokenize text
  let (sexp,rest) ← parseOne (tokens.length+1) tokens
  if !rest.isEmpty then throw (.invalid "extra raw source expressions")
  -- The writable table begins immediately after the pinned runtime at 471.
  let initial : SymbolTable :=
    {records := builtinSymbols.filter (fun p => p.1 < 471) ++ [(471,"LAMBDA")],next := 478}
  let (datum,table) ← (parseDatum 2048 sexp).run initial
  let (root,build) ← (materializeDatum datum).run {}
  let program : Program := {functions := [],body := .nil,symbols := table.records}
  let base ← compile program
  let mut data ← symbolBytes program base.layout
  for ((p,q),i) in build.heap.toList.zipIdx do
    for (b,j) in (wordBytes (pointerWord p) ++ wordBytes (pointerWord q)).zipIdx do
      data := data ++ [(32768+4*i+j,BitVec.ofNat 8 b)]
  return {base with initialHeap := build.heap, sourceRoot := root, dataBytes := data}

end SlispCompiler
