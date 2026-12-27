import SectorLispWasm.RepairedRecordRecursiveFieldLift
import SectorLispWasm.RepairedRawParsedProgram

namespace SectorLisp.WasmBridge.FieldLift
open RepairedReader

/-- Original partial-field READ lifts to the raw-field boundary with the same
    parser result, metadata, costs and events. Its initial field view is arbitrary. -/
theorem read_fields_cost {context : AssemblyReader.ReaderContext}
    {st out : AssemblyReader.ReaderState} {pointer : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadFieldsCost context st out pointer events cost) (fields : Nat → Option Cell) :
    ReadRawFieldsCost context (reader fields st) (refreshRawFields out) pointer events cost := by
  obtain ⟨parsed,copied,rfl⟩:=source
  exact ⟨reader fields parsed,read_cost copied fields,rfl⟩

/-- Carry an actual partial-field READ, the existing host-input reset and all18
    named Eval source derivation into raw-record semantics. The same heap, cache,
    keyboard/output histories, records, frontier, pointers, costs and events are
    retained; only the partial atomic view is extended. Source metadata stability
    is explicit and the same original metadata predicate is kept. Both GC orders
    and arbitrary original PRINT aliases remain in the lifted source derivation.
    Machine/resource certificate and full successful/failure proof remain separate. -/
theorem parsed_eval {metadata : PrimitiveSourceMetadata} (stable : StableMetadata metadata)
    {st parsed : AssemblyReader.ReaderState} {root : Ptr} {readEvents : List X86.BiosEvent} {readCost : Nat}
    (readSource : ReadFieldsCost browserReaderContext st parsed root readEvents readCost)
    (replacement : Option (List X86.BiosKey)) {out : AssemblyLisp.EvalState}
    {result : Ptr} {events : List X86.BiosEvent} {cost : Nat} {after : SourceNames}
    (source : RecordNamedEvalCost metadata (ParseBoundary.source parsed.eval replacement) root (.atom 0)
      out result events cost (.ofReader parsed) after) :
    ReadRawFieldsCost browserReaderContext (reader (rawFields (recordByte st.records)) st)
      (refreshRawFields parsed) root readEvents readCost ∧
    RawRecordNamedEvalCost metadata (ParseBoundary.source (refreshRawFields parsed).eval replacement)
      root (.atom 0) (state after out) result events cost (.ofReader (refreshRawFields parsed)) after ∧
    (refreshRawFields parsed).eval.data=parsed.eval.data ∧
    (refreshRawFields parsed).eval.cache=parsed.eval.cache ∧
    (refreshRawFields parsed).eval.world=parsed.eval.world ∧
    (refreshRawFields parsed).records=parsed.records ∧
    (refreshRawFields parsed).finish=parsed.finish ∧
    (refreshRawFields parsed).pending=parsed.pending ∧
    (state after out).data=out.data ∧ (state after out).cache=out.cache ∧ (state after out).world=out.world := by
  have coherent : (ParseBoundary.source parsed.eval replacement).atomicFields=
      AssemblyReader.recordAtomicFields (SourceNames.ofReader parsed).records :=
    AssemblyReader.read_fields_atomic (read_fields_cost_erases readSource)
  have lifted:=eval stable source coherent
  exact ⟨read_fields_cost readSource _,lifted.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SectorLisp.WasmBridge.FieldLift
#print axioms SectorLisp.WasmBridge.FieldLift.read_fields_cost
#print axioms SectorLisp.WasmBridge.FieldLift.parsed_eval
