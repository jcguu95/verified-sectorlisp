import SlispCompiler.Correctness.FullImageEvalApplyAnonymous9Events
import SlispCompiler.Correctness.FullImagePairlisDispatch2Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyAnonymous11Returned (auxiliary parameterAuxiliary : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImagePairlisDispatch2Returned parameterAuxiliary profiles
    (fullImageEvalApplyAnonymous9Returned auxiliary profiles before)

/-- Source-derived Pairlis inputs, original saved tail and evaluator caller
belong to the same actual dispatch endpoint. TEST is allowed either AF. -/
structure FullImageApplyPairlisDispatchPost (image : Image)
    (semantic : AssemblyConcrete.RuntimeEvalState) (before out : ArchitecturalState)
    (limit reserve mark : Nat) (parameters values localEnvironment functionTail : Ptr) : Prop where
  common : FullImageCallPre image semantic out limit reserve localEnvironment
  entry : out.ip = if SectorLisp.X86.encodePtr parameters = 0 then 404 else 348
  parametersWord : out.regs .di = SectorLisp.X86.encodePtr parameters
  parametersBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next parameters
  valuesWord : out.regs .si = SectorLisp.X86.encodePtr values
  valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values
  savedTail : SectorLisp.X86.loadWord out .ss (out.regs .sp) = SectorLisp.X86.encodePtr functionTail
  returnWord : SectorLisp.X86.loadWord out .ss (out.regs .sp+2) = 440
  savedMark : SectorLisp.X86.loadWord out .ss (out.regs .sp+4) = SectorLisp.X86.encodeCell mark
  savedEnvironment : SectorLisp.X86.loadWord out .ss (out.regs .sp+6) = SectorLisp.X86.encodePtr localEnvironment
  stack : out.regs .sp = before.regs .sp-2
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
    SectorLisp.X86.loadWord out .ss offset = SectorLisp.X86.loadWord before .ss offset

/-- ONE eleven-instruction execution from real435, through334 and338, to
Pairlis348 or EvCadr404. Both TEST auxiliary choices are independent; source
function fetches derive parameters and caller words without a machine history. -/
theorem fullCompile_eval_apply_anonymous11_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve childReserve mark address : Nat}
    {values localEnvironment tag functionTail parameters bodyTail : Ptr}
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
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch
        (fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch ∧
      (fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.pairlisDispatch parameterAuxiliary
          (SectorLisp.X86.applyLambda4 (SectorLisp.X86.applyDispatch auxiliary
            (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch))) ∧
      FullImageApplyPairlisDispatchPost image semantic before.bus.machine.arch
        (fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before).bus.machine.arch
        limit childReserve mark parameters values localEnvironment functionTail ∧
      FullImageGcRecursiveEventQuiet before
        (fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstPost,firstValues,firstValuesBound,
    firstReturn,firstMark,firstEnvironment,firstStack,firstCallers,firstQuiet⟩ :=
    fullCompile_eval_apply_anonymous9_events auxiliary profiles haltProfile waitProfile compiled pre entry
      savedFunction valuesWord functionBound valuesBound savedMark savedEnvironment upper covered functionCell tailCell platform quiet
  let middle := fullImageEvalApplyAnonymous9Returned auxiliary profiles before
  let final := fullImageEvalApplyAnonymous11Returned auxiliary parameterAuxiliary profiles before
  obtain ⟨lastEvents,lastRun,lastCore,lastArch,lastCommon,frame,lastIp,lastWords,lastQuiet⟩ :=
    fullCompile_pairlis_dispatch2_events (before := middle) parameterAuxiliary profiles haltProfile waitProfile
      compiled firstPost.common firstPost.entry platform {firstQuiet with inputs := rfl}
  have same : final.bus.machine.arch = SectorLisp.X86.pairlisDispatch parameterAuxiliary
      (SectorLisp.X86.applyLambda4 (SectorLisp.X86.applyDispatch auxiliary
        (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch))) :=
    lastArch.trans (congrArg (SectorLisp.X86.pairlisDispatch parameterAuxiliary) firstArch)
  have target : final.bus.machine.arch.ip = if SectorLisp.X86.encodePtr parameters = 0 then 404 else 348 := by
    rw [firstPost.parametersWord] at lastIp
    exact lastIp
  have sp : final.bus.machine.arch.regs .sp = middle.bus.machine.arch.regs .sp := congrFun frame.registers .sp
  have savedTail : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) =
      SectorLisp.X86.encodePtr functionTail := by
    rw [sp]
    exact (lastWords (middle.bus.machine.arch.regs .sp)).trans firstPost.savedTail
  have returnWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = 440 := by
    rw [sp]
    exact (lastWords (middle.bus.machine.arch.regs .sp+2)).trans firstReturn
  have markWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodeCell mark := by
    rw [sp]
    exact (lastWords (middle.bus.machine.arch.regs .sp+4)).trans firstMark
  have environmentWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+6) = SectorLisp.X86.encodePtr localEnvironment := by
    rw [sp]
    exact (lastWords (middle.bus.machine.arch.regs .sp+6)).trans firstEnvironment
  have callers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above below
    exact (lastWords offset).trans (firstCallers offset above below)
  have post : FullImageApplyPairlisDispatchPost image semantic before.bus.machine.arch final.bus.machine.arch
      limit childReserve mark parameters values localEnvironment functionTail :=
    ⟨lastCommon,target,(congrFun frame.registers .di).trans firstPost.parametersWord,firstPost.parametersBound,
      (congrFun frame.registers .si).trans firstValues,firstValuesBound,savedTail,returnWord,markWord,environmentWord,
      (congrFun frame.registers .sp).trans firstStack,callers⟩
  exact ⟨_,RunControl.steps_trans firstRun lastRun,fullImageGcArchitectureCore_steps_trans firstCore lastCore,
    same,post,{lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

end SlispCompiler.Correctness
