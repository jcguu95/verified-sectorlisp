import SectorLisp.AssemblyRead

namespace SectorLisp.AssemblyReader
open X86

/-- Current source atom bytes from the complete ordered original name records,
including each terminating NUL and the initialized unallocated zero suffix. -/
def recordByte : List (Nat × List Byte) → Nat → Byte
  | [], _ => 0
  | (offset,name)::rest, address =>
    if offset≤address ∧ address≤offset+name.length then
      name[address-offset]?.getD 0
    else recordByte rest address

def recordHalf (records : List (Nat × List Byte)) (address : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((recordByte records address).toNat+
    256*(recordByte records (address+1)).toNat)

/-- The current atom-valued partial field domain, derived from source bytes.
Raw cell-valued/invalid fields require further refinement and are not silently
identified with NIL. This domain includes new names and cross-boundary words. -/
def recordAtomicFields (records : List (Nat × List Byte)) (symbol : Nat) : Option Cell :=
  if symbol+3<32768 ∧ (recordHalf records symbol).toNat<32768 ∧
      (recordHalf records (symbol+2)).toNat<32768 then
    some (.atom (recordHalf records symbol).toNat,
      .atom (recordHalf records (symbol+2)).toNat)
  else none

/-- A complete READ has not fetched atomic fields during parsing. Its evaluator
boundary must expose the final actual name bytes rather than the initial table. -/
def refreshFields (st : ReaderState) : ReaderState :=
  {st with eval:={st.eval with atomicFields:=recordAtomicFields st.records}}

/-- Corrected full-READ boundary semantics. The existing recursive original
parser determines its result, heap, names, cache, world and ordered events;
only the explicit source field view is refreshed when returning to Eval.
Threading this relation through every evaluator primitive remains separate. -/
def ReadFields (context : ReaderContext) (st out : ReaderState)
    (value : Ptr) (events : List BiosEvent) : Prop :=
  ∃ parsed, Read context st parsed value events ∧ out=refreshFields parsed

theorem refresh_fields_frame (st : ReaderState) :
    (refreshFields st).eval.data=st.eval.data ∧
    (refreshFields st).eval.cache=st.eval.cache ∧
    (refreshFields st).eval.world=st.eval.world ∧
    (refreshFields st).records=st.records ∧
    (refreshFields st).finish=st.finish ∧
    (refreshFields st).pending=st.pending := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem read_fields_of_read {context : ReaderContext} {st parsed : ReaderState}
    {value : Ptr} {events : List BiosEvent} (source : Read context st parsed value events) :
    ReadFields context st (refreshFields parsed) value events := ⟨parsed,source,rfl⟩

theorem read_fields_atomic {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List BiosEvent} (source : ReadFields context st out value events) :
    out.eval.atomicFields=recordAtomicFields out.records := by
  obtain ⟨parsed,read,rfl⟩:=source
  rfl

theorem read_fields_source {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List BiosEvent} (source : ReadFields context st out value events) :
    ∃ parsed, Read context st parsed value events ∧
      out.eval.data=parsed.eval.data ∧ out.eval.cache=parsed.eval.cache ∧
      out.eval.world=parsed.eval.world ∧ out.records=parsed.records ∧
      out.finish=parsed.finish ∧ out.pending=parsed.pending ∧
      out.eval.atomicFields=recordAtomicFields parsed.records := by
  obtain ⟨parsed,source,rfl⟩:=source
  exact ⟨parsed,source,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.AssemblyReader
#print axioms SectorLisp.AssemblyReader.refresh_fields_frame
#print axioms SectorLisp.AssemblyReader.read_fields_of_read
#print axioms SectorLisp.AssemblyReader.read_fields_atomic
#print axioms SectorLisp.AssemblyReader.read_fields_source
