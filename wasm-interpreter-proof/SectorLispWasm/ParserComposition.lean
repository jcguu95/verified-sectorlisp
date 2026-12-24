import SectorLispWasm.Decoder
namespace SectorLisp.WasmBridge.ParserComposition
open Wasm Wasm.Binary
/-- Complete parsing commutes with a pure result transformation, retaining
all error and trailing-byte checks. No parser success is assumed globally. -/
theorem complete_map {α β : Type} (p : Reader α) (f : α → β) (s : ByteSlice) :
    complete (do let x ← p; pure (f x)) s = (complete p s).map f := by
  cases hr : p s with
  | error e => simp [complete,StateT.run,hr,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw]
  | ok pair =>
    rcases pair with ⟨x,rest⟩
    by_cases empty : rest.size=0 <;>
      simp [complete,StateT.run,hr,Bind.bind,StateT.bind,Pure.pure,StateT.pure,Except.bind,Except.pure,Except.map,throw,throwThe,MonadExceptOf.throw,empty]

/-- Compose the ACTUAL types section reader from its payload certificate. -/
theorem section_types (a : Decoder.Acc) (xs : Array FunctionType) (s : ByteSlice)
    (decoded : complete (vector Decoder.functionType) s=.ok xs) :
    complete (Decoder.readSection a .types) s=.ok {a with module:={a.module with types:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.functionType; pure {a with module:={a.module with types:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL imports section reader from its payload certificate. -/
theorem section_imports (a : Decoder.Acc) (xs : Array ModuleImport) (s : ByteSlice)
    (decoded : complete (vector Decoder.importFunction) s=.ok xs) :
    complete (Decoder.readSection a .imports) s=.ok {a with module:={a.module with imports:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.importFunction; pure {a with module:={a.module with imports:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL functions section reader from its payload certificate. -/
theorem section_functions (a : Decoder.Acc) (xs : Array Nat) (s : ByteSlice)
    (decoded : complete (vector u32) s=.ok xs) :
    complete (Decoder.readSection a .functions) s=.ok {a with functionTypes:=xs.toList} := by
  change complete (do let xs ← vector u32; pure {a with functionTypes:=xs.toList}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL tables section reader from its payload certificate. -/
theorem section_tables (a : Decoder.Acc) (xs : Array ModuleTable) (s : ByteSlice)
    (decoded : complete (vector Decoder.table) s=.ok xs) :
    complete (Decoder.readSection a .tables) s=.ok {a with module:={a.module with tables:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.table; pure {a with module:={a.module with tables:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL memories section reader from its payload certificate. -/
theorem section_memories (a : Decoder.Acc) (xs : Array MemoryType) (s : ByteSlice)
    (decoded : complete (vector memoryType) s=.ok xs) :
    complete (Decoder.readSection a .memories) s=.ok {a with module:={a.module with mems:=xs.toList}} := by
  change complete (do let xs ← vector memoryType; pure {a with module:={a.module with mems:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL globals section reader from its payload certificate. -/
theorem section_globals (a : Decoder.Acc) (xs : Array ModuleGlob) (s : ByteSlice)
    (decoded : complete (vector Decoder.global) s=.ok xs) :
    complete (Decoder.readSection a .globals) s=.ok {a with module:={a.module with globals:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.global; pure {a with module:={a.module with globals:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL exports section reader from its payload certificate. -/
theorem section_exports (a : Decoder.Acc) (xs : Array ModuleExport) (s : ByteSlice)
    (decoded : complete (vector Decoder.readExport) s=.ok xs) :
    complete (Decoder.readSection a .exports) s=.ok {a with module:={a.module with exports:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.readExport; pure {a with module:={a.module with exports:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL elements section reader from its payload certificate. -/
theorem section_elements (a : Decoder.Acc) (xs : Array ModuleElement) (s : ByteSlice)
    (decoded : complete (vector Decoder.element) s=.ok xs) :
    complete (Decoder.readSection a .elements) s=.ok {a with module:={a.module with elem:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.element; pure {a with module:={a.module with elem:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL code section reader from its payload certificate. -/
theorem section_code (a : Decoder.Acc) (xs : Array CodeFunc) (s : ByteSlice)
    (decoded : complete (vector Decoder.code) s=.ok xs) :
    complete (Decoder.readSection a .code) s=.ok {a with code:=xs.toList} := by
  change complete (do let xs ← vector Decoder.code; pure {a with code:=xs.toList}) s = _
  rw [complete_map,decoded]
  rfl

/-- Compose the ACTUAL data section reader from its payload certificate. -/
theorem section_data (a : Decoder.Acc) (xs : Array ModuleData) (s : ByteSlice)
    (decoded : complete (vector Decoder.dataSegment) s=.ok xs) :
    complete (Decoder.readSection a .data) s=.ok {a with module:={a.module with data:=xs.toList}} := by
  change complete (do let xs ← vector Decoder.dataSegment; pure {a with module:={a.module with data:=xs.toList}}) s = _
  rw [complete_map,decoded]
  rfl

/-- Reuse an existing exact codeBody certificate, expanding only its local groups. -/
theorem code_body (s : ByteSlice) (groups : Array (Nat × ValueType)) (body : Wasm.Expr)
    (decoded : complete (codeBody Decoder.inlineType Decoder.expression) s=.ok (groups,body)) :
    complete Decoder.code s=.ok ⟨groups.toList.flatMap (fun (n,t)=>List.replicate n t),body⟩ := by
  change complete (do let (groups,body) ← codeBody Decoder.inlineType Decoder.expression
                      pure (⟨groups.toList.flatMap (fun (n,t)=>List.replicate n t),body⟩ : CodeFunc)) s = _
  rw [complete_map,decoded]
  rfl
end SectorLisp.WasmBridge.ParserComposition

#print axioms SectorLisp.WasmBridge.ParserComposition.complete_map
#print axioms SectorLisp.WasmBridge.ParserComposition.section_types
#print axioms SectorLisp.WasmBridge.ParserComposition.section_imports
#print axioms SectorLisp.WasmBridge.ParserComposition.section_functions
#print axioms SectorLisp.WasmBridge.ParserComposition.section_tables
#print axioms SectorLisp.WasmBridge.ParserComposition.section_memories
#print axioms SectorLisp.WasmBridge.ParserComposition.section_globals
#print axioms SectorLisp.WasmBridge.ParserComposition.section_exports
#print axioms SectorLisp.WasmBridge.ParserComposition.section_elements
#print axioms SectorLisp.WasmBridge.ParserComposition.section_code
#print axioms SectorLisp.WasmBridge.ParserComposition.section_data
#print axioms SectorLisp.WasmBridge.ParserComposition.code_body
