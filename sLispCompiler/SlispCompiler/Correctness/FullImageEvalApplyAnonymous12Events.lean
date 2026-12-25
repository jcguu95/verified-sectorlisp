import SlispCompiler.Correctness.FullImageEvalApplyAnonymous11Events
import SlispCompiler.Correctness.FullImagePairlisLodsResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyAnonymous12Returned (auxiliary parameterAuxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImagePairlisLodsReturned profiles (fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before)

/-- Real349 input: the source argument CAR has been read into AX and SI is
on its cdr field. Parameters and the original evaluator caller are retained. -/
structure FullImageApplyPairlisPrepPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : ArchitecturalState) (limit reserve mark : Nat)
    (parameters values car localEnvironment functionTail : Ptr) : Prop where
  common : FullImageCallPre image semantic out limit reserve localEnvironment
  entry : out.ip = 349
  parametersWord : out.regs .di = SectorLisp.X86.encodePtr parameters
  parametersBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next parameters
  carWord : out.regs .ax = SectorLisp.X86.encodePtr car
  argumentTailField : out.regs .si = SectorLisp.X86.encodePtr values+2
  valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values
  savedTail : SectorLisp.X86.loadWord out .ss (out.regs .sp) = SectorLisp.X86.encodePtr functionTail
  returnWord : SectorLisp.X86.loadWord out .ss (out.regs .sp+2) = 440
  savedMark : SectorLisp.X86.loadWord out .ss (out.regs .sp+4) = SectorLisp.X86.encodeCell mark
  savedEnvironment : SectorLisp.X86.loadWord out .ss (out.regs .sp+6) = SectorLisp.X86.encodePtr localEnvironment
  stack : out.regs .sp = before.regs .sp-2
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
    SectorLisp.X86.loadWord out .ss offset = SectorLisp.X86.loadWord before .ss offset

/-- Source parameter-cell membership implies a nonzero actual machine word;
no branch outcome or successful machine history is supplied. -/
theorem fullImage_pairlis_parameter_nonzero {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : ArchitecturalState} {parameters p ps : Ptr}
    (heap : SectorLisp.X86.MachineHeap st semantic.eval.data.heap semantic.eval.data.next)
    (cell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps)) :
    SectorLisp.X86.encodePtr parameters ≠ 0 := by
  cases parameters with
  | atom symbol => cases cell
  | cell address =>
    have domain := heap.domain address p ps cell
    have capacity := heap.capacity
    have bound : address < 8192 := by omega
    intro zero
    have value := congrArg BitVec.toNat zero
    change (SectorLisp.X86.encodeCell address).toNat = 0 at value
    rw [SectorLisp.X86.encodeCell_toNat bound] at value
    omega

/-- All twelve actual instructions435→349, with source-determined nonempty
Pairlis dispatch and genuine LODSW RAM read, share one event/Core endpoint. -/
theorem fullCompile_eval_apply_anonymous12_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve childReserve mark address : Nat}
    {values localEnvironment tag functionTail parameters bodyTail p ps q qs : Ptr}
    (auxiliary parameterAuxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr (.cell address))
    (valuesWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.cell address))
    (valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (covered : 2+childReserve ≤ reserve)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address) = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail = some (parameters,bodyTail))
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap values = some (q,qs))
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 12 before.bus.machine.arch
        (fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch ∧
      (fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.pairlisArgument (SectorLisp.X86.pairlisDispatch parameterAuxiliary
          (SectorLisp.X86.applyLambda4 (SectorLisp.X86.applyDispatch auxiliary
            (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch)))) ∧
      FullImageApplyPairlisPrepPost image semantic before.bus.machine.arch
        (fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch
        limit childReserve mark parameters values q localEnvironment functionTail ∧
      FullImagePairlisLodsQuiet before
        (fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstPost,firstQuiet⟩ :=
    fullCompile_eval_apply_anonymous11_events auxiliary parameterAuxiliary profiles haltProfile waitProfile compiled pre entry
      savedFunction valuesWord functionBound valuesBound savedMark savedEnvironment upper covered functionCell tailCell platform quiet
  let middle := fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before
  let final := fullImageEvalApplyAnonymous12Returned auxiliary parameterAuxiliary profiles before
  have nonzero := fullImage_pairlis_parameter_nonzero firstPost.common.representation.runtime.evaluation.heap parameterCell
  have firstEntry : middle.bus.machine.arch.ip = 348 := by
    have target := firstPost.entry
    rw [if_neg nonzero] at target
    exact target
  obtain ⟨lastRun,lastCore,lastCommon,lastCar,lastField,lastWords,lastQuiet⟩ :=
    fullCompile_pairlis_lods_source_events (before := middle) profiles haltProfile waitProfile compiled firstPost.common
      firstEntry argumentCell firstPost.valuesWord platform {firstQuiet with inputs := rfl}
  have lastArch : final.bus.machine.arch = SectorLisp.X86.pairlisArgument middle.bus.machine.arch :=
    (fullImage_pairlis_lods_returned_arch profiles middle).trans (fullImage_pairlis_lods_arch middle.bus.machine.arch)
  have same := lastArch.trans (congrArg SectorLisp.X86.pairlisArgument firstArch)
  have sp : final.bus.machine.arch.regs .sp = middle.bus.machine.arch.regs .sp := by rw [lastArch];rfl
  have di : final.bus.machine.arch.regs .di = middle.bus.machine.arch.regs .di := by rw [lastArch];rfl
  have tailWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr functionTail := by
    rw [sp];exact (lastWords _).trans firstPost.savedTail
  have returnWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = 440 := by
    rw [sp];exact (lastWords _).trans firstPost.returnWord
  have markWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodeCell mark := by
    rw [sp];exact (lastWords _).trans firstPost.savedMark
  have environmentWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+6) = SectorLisp.X86.encodePtr localEnvironment := by
    rw [sp];exact (lastWords _).trans firstPost.savedEnvironment
  have callers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above below
    exact (lastWords offset).trans (firstPost.callerWords offset above below)
  have post : FullImageApplyPairlisPrepPost image semantic before.bus.machine.arch final.bus.machine.arch
      limit childReserve mark parameters values q localEnvironment functionTail :=
    ⟨lastCommon,lastQuiet.entry,di.trans firstPost.parametersWord,firstPost.parametersBound,lastCar,lastField,
      firstPost.valuesBound,tailWord,returnWord,markWord,environmentWord,sp.trans firstPost.stack,callers⟩
  exact ⟨_,RunControl.steps_trans firstRun (.next lastRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans firstCore (.succ lastCore (.zero _)),same,post,
    {lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

end SlispCompiler.Correctness
