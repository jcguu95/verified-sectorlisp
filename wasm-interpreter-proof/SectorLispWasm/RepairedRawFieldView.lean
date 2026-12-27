import SectorLispWasm.RepairedReadAtomicView
import SectorLispWasm.EvalMemory
import SectorLispWasm.RawWordEncoding
import SectorLispWasm.RepairedRecordAtomWidth

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The existing typed decoder retains the exact raw word for every accepted
atom or aligned cell. It does not infer allocation of a decoded cell. -/
theorem decoded_field_word {word : I32} {pointer : Ptr}
    (decoded : decodePointer word.toNat = some pointer) :
    Encodable pointer ∧ runtimeWord pointer = word := by
  obtain ⟨encoded,same⟩ := decoded_word_identity decoded
  refine ⟨encoded,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [runtimeWord_toNat encoded]
  exact same

/-- The existing typed decoder accepts exactly the native decoder8 condition:
an atom-region word or a word whose low two bits are zero. -/
theorem field_decoder_domain (word : I32) :
    decodePointer word.toNat ≠ none ↔
      word.toNat < 32768 ∨ word &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0 := by
  have mask : (word &&& BitVec.ofNat 32 3).toNat = word.toNat % 4 := by
    rw [BitVec.toNat_and]
    change word.toNat &&& 3 = word.toNat % 4
    simpa using Nat.and_two_pow_sub_one_eq_mod word.toNat 2
  have maskZero : word &&& BitVec.ofNat 32 3 = BitVec.ofNat 32 0 ↔ word.toNat % 4 = 0 := by
    have empty : (BitVec.ofNat 32 0).toNat = 0 := by decide
    constructor
    · intro same
      have value := congrArg BitVec.toNat same
      simpa only [mask,empty] using value
    · intro zero
      apply BitVec.eq_of_toNat_eq
      simpa only [mask,empty] using zero
  by_cases atom : word.toNat < 32768
  · simp [decodePointer,atom]
  · have shifted : (word.toNat-32768)%4 = word.toNat%4 := by omega
    rw [maskZero]
    simp [decodePointer,atom,word.isLt,shifted]

/-- Atom-region fields decoded with the existing representation, including
aligned cell-valued fields. Invalid raw words remain undefined. -/
def rawFields (view : Nat → X86.Byte) (symbol : Nat) : Option Cell :=
  if symbol+3 < 32768 then do
    let head ← decodePointer (sourceHalf view symbol).toNat
    let tail ← decodePointer (sourceHalf view (symbol+2)).toNat
    pure (head,tail)
  else none

theorem raw_fields_iff (view : Nat → X86.Byte) (symbol : Nat) (p q : Ptr) :
    rawFields view symbol = some (p,q) ↔
      symbol+3 < 32768 ∧ decodePointer (sourceHalf view symbol).toNat = some p ∧
      decodePointer (sourceHalf view (symbol+2)).toNat = some q := by
  unfold rawFields
  by_cases room : symbol+3 < 32768
  · simp only [room,ite_true]
    cases head : decodePointer (sourceHalf view symbol).toNat <;>
      cases tail : decodePointer (sourceHalf view (symbol+2)).toNat <;>
      simp [head,tail,eq_comm]
  · simp [room]

/-- The actual unsigned two-byte load supplies its own width. -/
theorem source_half_width (view : Nat → X86.Byte) (address : Nat) :
    (sourceHalf view address).toNat < 65536 := by
  have low := (view address).isLt
  have high := (view (address+1)).isLt
  have width : (view address).toNat + 256*(view (address+1)).toNat < 65536 := by omega
  simp only [sourceHalf,halfWord,BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) width

/-- The wider map satisfies the existing per-field width invariant, including
    cell-valued halfwords, without assuming that those cells are live. -/
theorem raw_fields_widths (view : Nat → X86.Byte) (st : AssemblyLisp.EvalState) :
    SourceHeap.AtomicFieldWidths {st with atomicFields := rawFields view} := by
  intro symbol p q found
  obtain ⟨room,head,tail⟩ := (raw_fields_iff view symbol p q).mp found
  refine ⟨by omega,?_,?_⟩
  · cases p <;> simpa only [PrintResultFits] using
      decoded_halfword_width (source_half_width view symbol) head
  · cases q <;> simpa only [PrintResultFits] using
      decoded_halfword_width (source_half_width view (symbol+2)) tail

/-- Every pair from the earlier atom-only view is retained exactly. This
extension also admits aligned raw cell fields without changing old results. -/
theorem raw_fields_extends_atoms {view : Nat → X86.Byte} {symbol : Nat} {p q : Ptr}
    (found : viewAtomicFields view symbol = some (p,q)) : rawFields view symbol = some (p,q) := by
  obtain ⟨room,head,tail,rfl,rfl⟩ := (view_atomic_fields_iff view symbol p q).mp found
  exact (raw_fields_iff _ _ _ _).mpr ⟨room,by simp [decodePointer,head],by simp [decodePointer,tail]⟩

/-- Actual atom-region bytes determine both decoded fields and both raw loads.
No successful CAR/CDR call or result-state representation is assumed. -/
theorem raw_fields_stored {m : Memory} {view : Nat → X86.Byte}
    (stored : ∀ address, address < 32768 → memoryView m.data address = view address)
    {symbol : Nat} {p q : Ptr} (found : rawFields view symbol = some (p,q)) :
    symbol+3 < 32768 ∧ Encodable p ∧ Encodable q ∧
      halfAt m symbol = runtimeWord p ∧ halfAt m (symbol+2) = runtimeWord q := by
  obtain ⟨room,head,tail⟩ := (raw_fields_iff _ _ _ _).mp found
  obtain ⟨hp,headWord⟩ := decoded_field_word head
  obtain ⟨hq,tailWord⟩ := decoded_field_word tail
  refine ⟨room,hp,hq,?_,?_⟩
  · rw [headWord]
    unfold halfAt sourceHalf
    rw [stored symbol (by omega),stored (symbol+1) (by omega)]
  · rw [tailWord]
    unfold halfAt sourceHalf
    rw [stored (symbol+2) (by omega),stored (symbol+2+1) (by omega)]

/-- The complete existing READ memory invariant supplies the wider field view
from the final actual RAM, while retaining the exact source heap and cache. -/
theorem ReaderMemory.raw_eval_memory {env : ReadRuntime}
    {st : AssemblyReader.ReaderState} {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env st dynamic m)
    (heap : AssocMemory st.eval.data.heap st.eval.data.next m) :
    EvalMemory {st.eval with atomicFields := rawFields (recordByte st.records)} m := by
  refine ⟨heap,memory.memory.atomMemory,?_⟩
  intro symbol p q found
  exact raw_fields_stored memory.atom_bytes found

/-- Both actual native CAR10/CDR11 calls follow from READ's final bytes for
every decoder-admitted atom-region pair, including cell-valued fields. Cell
allocation is required only by a later dereference, not by these raw loads. -/
theorem ReaderMemory.raw_field_calls {env : AssocRuntime}
    {st : AssemblyReader.ReaderState} {dynamic : List (Nat × List X86.Byte)} {m : Memory}
    (memory : ReaderMemory env.toReadRuntime st dynamic m)
    (heap : AssocMemory st.eval.data.heap st.eval.data.next m)
    {fuel finish : Nat} {steps cache pending scratch : I32} {s : StoreRecord}
    (state : ReadRuntimeState env.toReadRuntime st.eval.data.next fuel finish steps cache pending scratch s m)
    (caller : Frame) (instanceEq : caller.inst = env.inst)
    {symbol : Nat} {p q : Ptr} (found : rawFields (recordByte st.records) symbol = some (p,q)) :
    ReduceTrans (s,caller,[const32 (runtimeWord (.atom symbol)),.basic (.call 10)])
      (s,caller,[const32 (runtimeWord p)]) ∧
    ReduceTrans (s,caller,[const32 (runtimeWord (.atom symbol)),.basic (.call 11)])
      (s,caller,[const32 (runtimeWord q)]) := by
  exact (memory.raw_eval_memory heap).fields state caller instanceEq found

/-- Every finite original READ derives its own cost and actual native31 run.
The resulting evaluator memory includes every decoder-admitted raw field,
while the original parse result, heap, cache, records and I/O are retained.
Root resources and host capacities remain explicit; no child run or future
state, field representation or cost annotation is supplied as a premise. -/
theorem raw_read_evaluator_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext (readRawState st) out value events) :
    ∃ cost, ∀ (b : HostBindings) (s : StoreRecord) (caller : Frame) (m : Memory)
      (w : HostWorld) (fuel : Nat) (steps hits : I32) (dynamic : List (Nat × List X86.Byte)),
      EvaluatorState env st.eval.data.next fuel st.finish steps
        (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending)
        (BitVec.ofNat 32 bounds.scratch) hits s m →
      EvalMemory st.eval m →
      ReaderInputs env.toReadRuntime bounds st out cost s caller m w fuel steps dynamic →
      ∃ actions s' m' w' dynamic' consumed,
        BrowserRun b actions ⟨s,caller,[.basic (.call 31)],w⟩
          ⟨s',caller,[const32 (runtimeWord value)],w'⟩ ∧
        EvaluatorState env out.eval.data.next (fuel-cost) out.finish
          (steps+BitVec.ofNat 32 cost) (BitVec.ofNat 32 out.eval.cache.toNat)
          (extendedByte out.pending) (BitVec.ofNat 32 bounds.scratch) hits s' m' ∧
        EvalMemory {out.eval with atomicFields := rawFields (recordByte out.records)} m' ∧
        Encodable value ∧ ReaderMemory env.toReadRuntime out dynamic' m' ∧
        ScanMemory bounds m' ∧ lengthMem m ≤ lengthMem m' ∧
        ReadSourceEffects browserReaderContext (readRawState st) out events consumed ∧
        ScanEffects w w' ((readRawState st).eval.world.keys.take consumed) ∧
        ScanInput w' out.eval.world.keys ∧ ReaderStoreFrame s s' ∧
        ScanPreserves m m' st.finish := by
  obtain ⟨cost,costed⟩ := read_cost_exists browserReaderContext source
  refine ⟨cost,?_⟩
  intro b s caller m w fuel steps hits dynamic state memory inputs
  obtain ⟨actions,s',m',w',dynamic',consumed,run,result,heap,encoded,atomic,
    names,pages,growth,sourceEffects,effects,input',frame,bytesFrame⟩ :=
    evaluator_read_heap_correct env bounds b costed s caller m w fuel steps hits
      dynamic state memory inputs
  exact ⟨actions,s',m',w',dynamic',consumed,run,result,names.raw_eval_memory heap,
    encoded,names,pages,growth,sourceEffects,effects,input',frame,bytesFrame⟩

end SectorLisp.WasmBridge.RepairedReader

#print axioms SectorLisp.WasmBridge.RepairedReader.decoded_field_word
#print axioms SectorLisp.WasmBridge.RepairedReader.field_decoder_domain
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_fields_iff
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_fields_extends_atoms
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_fields_stored
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.raw_eval_memory
#print axioms SectorLisp.WasmBridge.RepairedReader.ReaderMemory.raw_field_calls
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_read_evaluator_correct

#print axioms SectorLisp.WasmBridge.RepairedReader.source_half_width
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_fields_widths
