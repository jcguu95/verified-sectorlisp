import SlispCompiler.Correctness.FullImageEvalEntryConstruction
import SlispCompiler.Correctness.FullImageCallPre

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The certified full-image resources already retain the exact ordered event
    contract used by the old GC/READ/PRINT refinement.  In particular, the
    first-return, universal observed-return and source semantics all mention
    the same `events`; no reconstruction from printed output is needed. -/
theorem FullImagePreEntryResources.semantic_event_contract
    {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {initialMachine : State} {world : BiosWorld} {limit reserve : Nat}
    {result : Ptr} {events : List BiosEvent}
    (resources : FullImagePreEntryResources image input output initialMachine
      world limit reserve result events) :
    RuntimeEvalFirstReturnGoal input output limit reserve image.sourceRoot
        image.initialEnvironment result events ∧
      RuntimeEvalObservedGoal input output limit reserve image.sourceRoot
        image.initialEnvironment result events ∧
      AssemblyLisp.CarFirst.Eval
        (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval image.sourceRoot image.initialEnvironment output.eval result events :=
  ⟨resources.firstReturn,resources.observed,resources.semantic⟩

/-- A successful full compiler fixes the executable segment at `0x2000`.
    Consequently no actual full-image call precondition can satisfy the
    historical common runtime-call contract, which hard-codes CS=`0x07c0`.
    This applies equally to Eval, GC, READ and PRINT wrappers. -/
theorem FullImageCallPre.not_runtimeCallPre {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat} {environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageCallPre image semantic machine limit reserve environment) :
    ¬ RuntimeCallPre semantic machine limit reserve environment := by
  intro legacy
  have fullCs : machine.segments .cs = (0x2000 : Word) := by
    calc
      _ = BitVec.ofNat 16 image.executionSegment := entry.codeSegment
      _ = BitVec.ofNat 16 0x2000 := by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]
      _ = (0x2000 : Word) := by decide
  have impossible : (0x2000 : Word) = (0x07c0 : Word) :=
    fullCs.symm.trans legacy.cs
  have separated : (0x2000 : Word) ≠ (0x07c0 : Word) := by decide
  exact separated impossible

/-- Eval specialization of the common segment obstruction. -/
theorem FullImageEvalEntry.not_runtimeCallPre {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageEvalEntry image semantic machine limit reserve) :
    ¬ RuntimeCallPre semantic machine limit reserve image.initialEnvironment :=
  entry.toFullImageCallPre.not_runtimeCallPre compiled

/-- In particular, the actual full-image Eval entry cannot be supplied to
    `RuntimeEvalFirstReturnGoal` or `RuntimeEvalObservedGoal`, both of which
    quantify over the historical `RuntimeEvalEntry`.  A sound continuation
    must generalize those machine proofs to the patched/native call contract
    (or prove the actual native route), rather than identifying the segments. -/
theorem FullImageEvalEntry.not_runtimeEvalEntry {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (entry : FullImageEvalEntry image semantic machine limit reserve) :
    ¬ RuntimeEvalEntry semantic machine limit reserve image.sourceRoot
      image.initialEnvironment := by
  intro legacy
  exact entry.not_runtimeCallPre compiled legacy.toRuntimeCallPre

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImagePreEntryResources.semantic_event_contract
#print axioms SlispCompiler.Correctness.FullImageCallPre.not_runtimeCallPre
#print axioms SlispCompiler.Correctness.FullImageEvalEntry.not_runtimeCallPre
#print axioms SlispCompiler.Correctness.FullImageEvalEntry.not_runtimeEvalEntry
