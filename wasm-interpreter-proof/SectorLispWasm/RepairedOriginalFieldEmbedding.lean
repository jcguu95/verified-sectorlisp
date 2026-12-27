import SectorLispWasm.RepairedRecordFieldLift

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The same actual memory embeds each defined original atomic pair into
    its byte-derived raw view. No equality with the refreshed partial map,
    ASCII restriction, or future field-call execution is required. -/
theorem EvalMemory.original_raw_field {st : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory st m) {view : Nat → X86.Byte}
    (bytes : ∀ address, address<32768 → memoryView m.data address=view address)
    {symbol : Nat} {p q : Ptr} (found : st.atomicFields symbol=some (p,q)) :
    rawFields view symbol=some (p,q) := by
  obtain ⟨room,hp,hq,head,tail⟩:=memory.atoms symbol p q found
  have headBytes : halfAt m symbol=sourceHalf view symbol := by
    unfold halfAt sourceHalf
    rw [bytes symbol (by omega),bytes (symbol+1) (by omega)]
  have tailBytes : halfAt m (symbol+2)=sourceHalf view (symbol+2) := by
    unfold halfAt sourceHalf
    rw [bytes (symbol+2) (by omega),bytes (symbol+2+1) (by omega)]
  exact (raw_fields_iff _ _ _ _).mpr ⟨room,
    by rw [←headBytes,head];exact decode_runtimeWord hp,
    by rw [←tailBytes,tail];exact decode_runtimeWord hq⟩

/-- READ's actual record-memory representation retains every original
    selected fetch, including a frozen initial field map. Heap identity is
    exact; no global refreshed-map equality is assumed. -/
theorem ReaderMemory.original_raw_fetch {env : ReadRuntime}
    {st : AssemblyReader.ReaderState} {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (names : ReaderMemory env st dynamic m) (memory : EvalMemory st.eval m)
    {pointer p q : Ptr} (found : AssemblyLisp.fetch st.eval pointer=some (p,q)) :
    AssemblyLisp.fetch {st.eval with atomicFields:=rawFields (recordByte st.records)} pointer=
      some (p,q) := by
  cases pointer with
  | cell address => exact found
  | atom symbol => exact memory.original_raw_field names.atom_bytes found

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.original_raw_field
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.original_raw_fetch
