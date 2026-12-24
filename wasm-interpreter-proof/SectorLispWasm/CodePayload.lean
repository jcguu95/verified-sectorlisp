import SectorLispWasm.ParserWindows
namespace SectorLisp.WasmBridge.CodePayload
open Wasm Wasm.Binary
private def failAt {α : Type} (offset : Nat) (message : String) : Reader α :=
  throw {offset,message}
/-- EXACT inner reader of foundation codeBody: local count, local groups,
32-bit local bound, and the same structured expression reader. -/
def payload : Reader (Array (Nat × ValueType) × Wasm.Expr) := do
  let count ← u32
  let s ← get
  if count > s.size / 2 then failAt s.start "local groups exceed function body"
  let mut total := 0
  let mut groups := #[]
  for _ in [:count] do
    let pos := (← get).start
    let n ← u32
    total := total + n
    if total ≥ 2^32 then failAt pos "too many locals"
    groups := groups.push (n, ← Decoder.inlineType)
  return (groups, ← Decoder.expression)
/-- Definitional equality to the original foundation reader, NOT a replacement grammar. -/
theorem body_reader : codeBody Decoder.inlineType Decoder.expression =
    (do let bytes ← take (← u32)
        liftM (m := Except DecodeError) (complete payload bytes)) := by rfl
/-- Construct a raw codeBody success with the EXACT caller cursor. -/
theorem body_raw (s afterHeader bytes rest : ByteSlice) (n : Nat)
    (groups : Array (Nat × ValueType)) (body : Wasm.Expr)
    (header : u32 s=.ok (n,afterHeader)) (window : take n afterHeader=.ok (bytes,rest))
    (decoded : complete payload bytes=.ok (groups,body)) :
    codeBody Decoder.inlineType Decoder.expression s=.ok ((groups,body),rest) := by
  rw [body_reader]
  simp [Bind.bind,StateT.bind,Except.bind,header,window,decoded,liftM,
    MonadLift.monadLift,MonadLiftT.monadLift,StateT.lift,Pure.pure,Except.pure]
/-- Expand local groups through the ACTUAL Decoder.code, preserving that cursor. -/
theorem code_raw (s afterHeader bytes rest : ByteSlice) (n : Nat)
    (groups : Array (Nat × ValueType)) (body : Wasm.Expr)
    (header : u32 s=.ok (n,afterHeader)) (window : take n afterHeader=.ok (bytes,rest))
    (decoded : complete payload bytes=.ok (groups,body)) :
    Decoder.code s=.ok (⟨groups.toList.flatMap (fun (n,t)=>List.replicate n t),body⟩,rest) := by
  have h:=body_raw s afterHeader bytes rest n groups body header window decoded
  simp [Decoder.code,Bind.bind,StateT.bind,Except.bind,Pure.pure,StateT.pure,Except.pure,h]

/-- Isolated codeBody decoding equals its inner payload decoding when its caller
suffix is empty. This transports existing31 body certificates without re-parsing. -/
theorem complete_body (s afterHeader bytes rest : ByteSlice) (n : Nat)
    (header : u32 s=.ok (n,afterHeader)) (window : take n afterHeader=.ok (bytes,rest))
    (empty : rest.size=0) :
    complete (codeBody Decoder.inlineType Decoder.expression) s=complete payload bytes := by
  rw [body_reader]
  rw [complete]
  cases h : complete payload bytes with
  | error e =>
    simp [StateT.run,Bind.bind,StateT.bind,Except.bind,header,window,h,liftM,
      MonadLift.monadLift,MonadLiftT.monadLift,StateT.lift,Pure.pure,Except.pure]
  | ok value =>
    simp [StateT.run,Bind.bind,StateT.bind,Except.bind,header,window,h,empty,liftM,
      MonadLift.monadLift,MonadLiftT.monadLift,StateT.lift,Pure.pure,Except.pure]
/-- Reuse a COMPLETE existing body certificate for the EXACT inner byte window. -/
theorem inner_of_complete (s afterHeader bytes rest : ByteSlice) (n : Nat)
    (groups : Array (Nat × ValueType)) (body : Wasm.Expr)
    (header : u32 s=.ok (n,afterHeader)) (window : take n afterHeader=.ok (bytes,rest))
    (empty : rest.size=0)
    (decoded : complete (codeBody Decoder.inlineType Decoder.expression) s=.ok (groups,body)) :
    complete payload bytes=.ok (groups,body) := by
  rw [←complete_body s afterHeader bytes rest n header window empty]
  exact decoded

end SectorLisp.WasmBridge.CodePayload
#print axioms SectorLisp.WasmBridge.CodePayload.body_reader
#print axioms SectorLisp.WasmBridge.CodePayload.body_raw
#print axioms SectorLisp.WasmBridge.CodePayload.code_raw

#print axioms SectorLisp.WasmBridge.CodePayload.complete_body
#print axioms SectorLisp.WasmBridge.CodePayload.inner_of_complete
