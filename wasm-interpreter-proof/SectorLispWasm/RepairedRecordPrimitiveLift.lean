import SectorLispWasm.RepairedRecordFieldLift
import SectorLispWasm.RepairedRecordNamedSourceCost
import SectorLispWasm.RepairedRawConcreteAnnotation

namespace SectorLisp.WasmBridge.FieldLift
open RepairedReader

/-- Replace the field view across the actual original reader derivation,
    retaining its exact metadata predicate, before/after records, result,
    state components, cost and ordered events. -/
theorem read {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedReadCost metadata st arguments first environment out result events cost before after) :
    out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
    RawRecordNamedReadCost metadata (state before st) arguments first environment (state after out)
      result events cost before after := by
  obtain ⟨input,final,boundary,initial,finish,beforeEq,afterEq,parsed,copied,finalEq⟩:=source
  subst final
  subst before
  subst after
  subst st
  subst out
  let fields:=rawFields (recordByte input.records)
  refine ⟨rfl,reader fields input,refreshRawFields (reader fields parsed),
    stable.read _ _ fields boundary,rfl,rfl,rfl,rfl,reader fields parsed,?_,rfl⟩
  exact read_cost copied fields

/-- Lift original PRINT without choosing a different returned pointer alias,
    changing BIOS registers/events or weakening the source metadata predicate. -/
theorem print {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : RecordNamedPrintCost metadata st arguments first environment out result events cost before after)
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields before.records) :
    out.atomicFields=AssemblyReader.recordAtomicFields after.records ∧
    RawRecordNamedPrintCost metadata (state before st) arguments first environment (state after out)
      result events cost before after := by
  obtain ⟨rfl,boundary,registers,requests,execution,returned,live,rfl,eventEq⟩:=source
  exact ⟨coherent,rfl,stable.print _ _ _ boundary,registers,requests,
    print_arguments_cost execution _,returned,live,rfl,eventEq⟩

/-- The actual carried metadata family satisfies the stability duty by its
    definition. Other metadata families must prove their own duty. -/
theorem carried_metadata_stable : StableMetadata RawConcrete.carriedMetadata := by
  constructor <;> intros <;> trivial

end SectorLisp.WasmBridge.FieldLift
#print axioms SectorLisp.WasmBridge.FieldLift.read
#print axioms SectorLisp.WasmBridge.FieldLift.print
#print axioms SectorLisp.WasmBridge.FieldLift.carried_metadata_stable
