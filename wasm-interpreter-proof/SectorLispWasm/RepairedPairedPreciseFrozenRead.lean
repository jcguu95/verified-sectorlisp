import SectorLispWasm.RepairedPairedFrozenRead
import SectorLispWasm.RepairedExactEvaluationInputs
import SectorLispWasm.RepairedPairedFrozenFields
import SectorLispWasm.RepairedPairedPreciseApplyRead
import SectorLispWasm.RepairedNamedPrimitiveSource
import SectorLispWasm.NamedSourceCost

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- ORIGINAL frozen named READ constructs actual Apply19/native31 and the
SAME paired Eval contract while retaining its unchanged partial atomic map and
metadata witness. Every byte below its entry name frontier is preserved by the
original parser, giving final inclusion without a frozen-view machine oracle.
The protected initial source domain and scalar/host capacities remain explicit;
no child IH, source refresh, metadata stability or target state/run is assumed. -/
theorem paired_precise_evaluation_frozen_read (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments first tail environment result : Ptr} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedReadCost metadata st arguments first environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.read) (found : AssemblyLisp.fetch st arguments=some (first,tail))
    (ceiling : EvaluationCeiling) (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (cost+1) ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have same:=RepairedReader.builtin_read_symbol kind
  subst symbol
  obtain ⟨reader,parsed,boundary,initial,finish,old,new,read⟩:=source
  subst st
  subst out
  subst before
  subst after
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  let actualReader : AssemblyReader.ReaderState := {reader with eval:=actual}
  have readerPair : PairedReaderState reader actualReader sigma :=
    ⟨paired.heap,paired.cache,paired.world,rfl,rfl,rfl⟩
  obtain ⟨actualFinal,actions,s',m',w',dynamic',finalPair,run,finalState,encoded,growth,effects,inputFinal⟩:=
    paired_precise_apply_read_correct env bounds b read actualReader sigma readerPair arguments first tail environment found
      paired.included paired.atoms fuel steps pending hits s m caller w dynamic inputs.state inputs.limits
      (Nat.le_trans heapBound inputs.heapSpace) (Nat.le_trans atomBound inputs.atomSpace)
      (by simpa only [paired.world] using inputs.queueBound) (by simpa only [paired.world] using inputs.enough) inputs.instanceEq (by simpa only [paired.world] using inputs.input)
      (by simpa only [paired.world] using inputs.valid) inputs.noMutations (by simpa only [hitWorld,paired.world] using inputs.outputRoom)
      (by simpa only [hitWorld,paired.world] using inputs.eventRoom)
  have namesEq : SourceNames.ofReader actualFinal=SourceNames.ofReader parsed := by
    unfold SourceNames.ofReader
    rw [←finalPair.records,←finalPair.finish]
  have finalPaired : PairedEvaluationState parsed.eval actualFinal.eval sigma (SourceNames.ofReader parsed) := by
    rw [←namesEq]
    exact paired_reader_frozen_fields read finalPair paired.included paired.atoms below
  rw [namesEq] at finalState
  have actualHeap : actualFinal.eval.data.next≤ceiling.heap := by rw [←finalPair.heap.nextEq];exact heapBound
  refine ⟨actualFinal.eval,sigma,finalPaired,fun _ _=>rfl,?_⟩
  exact ⟨actions,s',m',w',extendedByte actualFinal.pending,hits,dynamic',run,finalState,actualHeap,
    atomBound,encoded,growth,effects,inputFinal⟩


end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_frozen_read
