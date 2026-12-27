import SectorLispWasm.RepairedPairedRead
import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.ReadCostProperties
import SectorLispWasm.RepairedPrimitiveHeapInvariant

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- A fresh record at the current frontier changes no earlier byte, even when
previous records leave gaps. This is a pure source fact, not a memory frame. -/
theorem record_byte_append_before (records : List (Nat × List X86.Byte)) (finish : Nat)
    (token : List X86.Byte) (address : Nat) (before : address<finish) :
    recordByte (records++[(finish,token)]) address=recordByte records address := by
  induction records with
  | nil => simp only [List.nil_append,recordByte];simp [show ¬(finish≤address ∧ address≤finish+token.length) by omega]
  | cons entry rest ih =>
    rcases entry with ⟨offset,name⟩
    simp only [List.cons_append,recordByte]
    split <;> simp_all

/-- Interning preserves all bytes below its old source frontier. -/
theorem intern_record_prefix (st : AssemblyReader.ReaderState) (token : List X86.Byte) :
    st.finish≤(AssemblyReader.internState st token).finish ∧
    ∀ address,address<st.finish → recordByte (AssemblyReader.internState st token).records address=recordByte st.records address := by
  unfold AssemblyReader.internState X86.internName
  split
  · exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  · exact ⟨by change st.finish≤st.finish+token.length+1;omega,fun address before=>record_byte_append_before st.records st.finish token address before⟩

/-- All five mutual parser constructors preserve every byte below the entry
frontier. Nested head/tail parsing uses proven frontier growth to compose the
prefixes. No future memory, canonical source records or target run is assumed. -/
theorem read_cost_record_prefix (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost context st out value events cost) :
    st.finish≤out.finish ∧ ∀ address,address<st.finish → recordByte out.records address=recordByte st.records address := by
  refine ReadCost.rec
    (motive_1:=fun st out value events cost _=>st.finish≤out.finish ∧ ∀ address,address<st.finish → recordByte out.records address=recordByte st.records address)
    (motive_2:=fun token st out value events cost _=>st.finish≤out.finish ∧ ∀ address,address<st.finish → recordByte out.records address=recordByte st.records address)
    (motive_3:=fun st out value events cost _=>st.finish≤out.finish ∧ ∀ address,address<st.finish → recordByte out.records address=recordByte st.records address)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih;exact ih
  · intro st token different nonempty;exact intern_record_prefix st token
  · intro st out value events cost child ih;exact ih
  · intro st result parsed closing;exact ⟨Nat.le_refl _,fun _ _=>rfl⟩
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    refine ⟨Nat.le_trans ihHead.1 ihTail.1,?_⟩
    intro address before
    exact (ihTail.2 address (Nat.lt_of_lt_of_le before ihHead.1)).trans (ihHead.2 address before)

/-- The original frozen atomic map remains included after every finite READ.
The source domain lies below its entry frontier; pure record-byte preservation
and exact final paired records derive the field relation. Full original/raw
field equality is not required, and no final source metadata is replaced. -/
theorem paired_reader_frozen_fields {context : AssemblyReader.ReaderContext}
    {reader parsed actual : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {sigma : Nat → Nat}
    (source : ReadCost context (RepairedReader.readRawState reader) parsed value events cost)
    (paired : PairedReaderState parsed actual sigma)
    (included : PartialFieldLift.Included reader.eval (SourceNames.ofReader reader))
    (atoms : AtomFields reader.eval) (below : RepairedReader.ReaderAtomicBelow reader) :
    PairedEvaluationState parsed.eval actual.eval sigma (SourceNames.ofReader actual) := by
  have atomic : parsed.eval.atomicFields=reader.eval.atomicFields := by
    simpa only [RepairedReader.readRawState] using
      SourceHeap.read_atomic_fields context (st:=RepairedReader.readRawState reader) (read_cost_erases context source)
  have recordPrefix : reader.finish≤parsed.finish ∧
      ∀ address,address<reader.finish → recordByte parsed.records address=recordByte reader.records address := by
    simpa only [RepairedReader.readRawState] using read_cost_record_prefix context source
  refine ⟨paired.heap,paired.cache,paired.world,?_,?_⟩
  · intro symbol p q found
    rw [atomic] at found
    have before:=below symbol p q found
    have initial:=included symbol p q found
    change rawFields (recordByte reader.records) symbol=some (p,q) at initial
    have head : sourceHalf (recordByte parsed.records) symbol=sourceHalf (recordByte reader.records) symbol := by
      simp only [sourceHalf,recordPrefix.2 symbol (by omega),recordPrefix.2 (symbol+1) (by omega)]
    have tail : sourceHalf (recordByte parsed.records) (symbol+2)=sourceHalf (recordByte reader.records) (symbol+2) := by
      simp only [sourceHalf,recordPrefix.2 (symbol+2) (by omega),recordPrefix.2 (symbol+2+1) (by omega)]
    change rawFields (recordByte actual.records) symbol=some (p,q)
    rw [←paired.records]
    simpa only [rawFields,head,tail] using initial
  · intro symbol p q found
    rw [atomic] at found
    exact atoms symbol p q found

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.record_byte_append_before
#print axioms SectorLisp.WasmBridge.RawGcBoundary.intern_record_prefix
#print axioms SectorLisp.WasmBridge.RawGcBoundary.read_cost_record_prefix
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_reader_frozen_fields
