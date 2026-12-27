import SectorLispWasm.RepairedPairedApplyRead
import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.RepairedRecordNamedPrimitiveSource
import SectorLispWasm.RepairedRecordHeapInvariant

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Exact paired records derive inclusion of the original atom-only refreshed
READ view in the actual decoder view. This keeps the original source refresh;
it imposes no full original/raw field-map equality or future raw-state premise. -/
theorem PairedReaderState.refreshed {source actual : AssemblyReader.ReaderState} {sigma : Nat → Nat}
    (paired : PairedReaderState source actual sigma) :
    PairedEvaluationState (AssemblyReader.refreshFields source).eval actual.eval sigma (SourceNames.ofReader actual) := by
  refine ⟨paired.heap,paired.cache,paired.world,?_,SourceHeap.record_atomic_atoms source⟩
  intro symbol p q found
  change AssemblyReader.recordAtomicFields source.records symbol=some (p,q) at found
  rw [source_record_fields] at found
  change rawFields (recordByte actual.records) symbol=some (p,q)
  rw [←paired.records]
  exact raw_fields_extends_atoms found

/-- The ORIGINAL named READ cost and its unchanged metadata boundary construct
full actual Apply19/native31 and the SAME general paired Eval contract. Original
atom-only refreshed fields and actual raw fields remain distinct; final source
inclusion/atom shape follow from paired records. No child IH, metadata stability,
future target state/run or full field-map equality is assumed. Source final
heap/name capacity and admitted initial host/resources remain explicit duties. -/
theorem paired_evaluation_named_read (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : RecordNamedReadCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.read) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms) :
    PairedEvaluationSimulation env bounds b st out before after result events (cost+1) ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have same:=RepairedReader.builtin_read_symbol kind
  subst symbol
  obtain ⟨reader,final,boundary,initial,finish,old,new,parsed,read,finalEq⟩:=source
  subst final
  subst st
  subst out
  subst before
  subst after
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let actualReader : AssemblyReader.ReaderState := {reader with eval:=actual}
  have readerPair : PairedReaderState reader actualReader sigma :=
    ⟨paired.heap,paired.cache,paired.world,rfl,rfl,rfl⟩
  obtain ⟨actualFinal,actions,s',m',w',dynamic',finalPair,run,finalState,encoded,growth,effects,inputFinal⟩:=
    paired_apply_read_correct env bounds b read actualReader sigma readerPair arguments first tail environment found
      paired.included paired.atoms fuel steps pending hits s m caller w dynamic inputs.state inputs.limits
      (Nat.le_trans heapBound inputs.heapSpace) (Nat.le_trans atomBound inputs.atomSpace)
      (by simpa only [paired.world] using inputs.queueBound) (by simpa only [paired.world] using inputs.enough) inputs.instanceEq (by simpa only [paired.world] using inputs.input)
      (by simpa only [paired.world] using inputs.valid) inputs.noMutations (by simpa only [hitWorld,paired.world] using inputs.outputRoom)
      (by simpa only [hitWorld,paired.world] using inputs.eventRoom)
  have namesEq : SourceNames.ofReader actualFinal=SourceNames.ofReader parsed := by
    unfold SourceNames.ofReader
    rw [←finalPair.records,←finalPair.finish]
  have finalPaired : PairedEvaluationState (AssemblyReader.refreshFields parsed).eval actualFinal.eval sigma
      (SourceNames.ofReader (AssemblyReader.refreshFields parsed)) := by
    change PairedEvaluationState (AssemblyReader.refreshFields parsed).eval actualFinal.eval sigma (SourceNames.ofReader parsed)
    rw [←namesEq]
    exact finalPair.refreshed
  rw [namesEq] at finalState
  have actualHeap : actualFinal.eval.data.next≤ceiling.heap := by rw [←finalPair.heap.nextEq];exact heapBound
  refine ⟨actualFinal.eval,sigma,finalPaired,fun _ _=>rfl,?_⟩
  exact ⟨actions,s',m',w',extendedByte actualFinal.pending,hits,dynamic',run,finalState,actualHeap,
    atomBound,encoded,growth,effects,inputFinal⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.refreshed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_named_read
