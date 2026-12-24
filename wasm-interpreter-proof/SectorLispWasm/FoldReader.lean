import SectorLispWasm.Decoder
namespace SectorLisp.WasmBridge.FoldReader
open Wasm Wasm.Binary
private def failAt {α : Type} (offset : Nat) (message : String) : Reader α :=
  throw {offset,message}
private def sectionOfId : UInt8 → Option Section
  | 1 => some .types | 2 => some .imports | 3 => some .functions
  | 4 => some .tables | 5 => some .memories | 13 => some .tags
  | 6 => some .globals | 7 => some .exports | 8 => some .start
  | 9 => some .elements | 12 => some .dataCount | 10 => some .code
  | 11 => some .data | _ => none
/-- Exact reader body of foundation foldSections. The generic identity below
checks its private helper definitions and all framing/order/error behavior. -/
def reader {α : Type} (init : α) (readSection : α → Section → Reader α) : Reader α := do
  for expected in [0,0x61,0x73,0x6d,1,0,0,0] do
    let pos := (←get).start
    if (←byte)!=expected then failAt pos "bad module header"
  let mut acc := init
  let mut rank := 0
  for _ in [:((←get).size/2)] do
    let input ← get
    if input.size==0 then break
    let id ← byte
    let payload ← take (←u32)
    if id==0 then
      let _ ← liftM (m:=Except DecodeError) (name.run payload)
      pure ()
    else
      let some kind := sectionOfId id | failAt input.start "unknown section id"
      let next := kind.ctorIdx+1
      if next≤rank then failAt input.start "duplicate or out-of-order section"
      rank:=next
      acc ← liftM (m:=Except DecodeError) (complete (readSection acc kind) payload)
  return acc
/-- Definitional equality for EVERY buffer, accumulator and section callback.
No complete module success or future machine execution is assumed. -/
theorem fold_reader {α : Type} (bytes : ByteArray) (init : α) (readSection : α → Section → Reader α) :
    foldSections bytes init readSection=complete (reader init readSection) bytes.toByteSlice := by rfl
end SectorLisp.WasmBridge.FoldReader
#print axioms SectorLisp.WasmBridge.FoldReader.fold_reader
