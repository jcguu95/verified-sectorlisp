import SlispCompiler.Correctness.FullImageApplyLambdaResources
import SlispCompiler.Correctness.FullImageEvalApplyDispatch5Events

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyAnonymous9Returned (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :=
  fullImageApplyLambda4Returned profiles (fullImageEvalApplyDispatch5Returned auxiliary profiles before)

/-- The actual full-image435 prefix, arbitrary-AF dispatch and anonymous
lambda entry share ONE event trace, source parameters, full runtime/child
reserve, true440 and original mark/environment/higher caller words. -/
theorem fullCompile_eval_apply_anonymous9_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory} {limit reserve childReserve mark address : Nat}
    {values localEnvironment tag functionTail parameters bodyTail : Ptr}
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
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
        (.ordinary (fullImageEvalApplyAnonymous9Returned auxiliary profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 9 before.bus.machine.arch
        (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch ∧
      (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch =
        SectorLisp.X86.applyLambda4 (SectorLisp.X86.applyDispatch auxiliary (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch)) ∧
      FullImageApplyLambdaEntryPost image semantic (fullImageEvalApplyDispatch5Returned auxiliary profiles before).bus.machine.arch
        (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch limit childReserve localEnvironment functionTail parameters ∧
      (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch.regs .si = SectorLisp.X86.encodePtr values ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next values ∧
      SectorLisp.X86.loadWord (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch .ss
        ((fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch.regs .sp+2) = 440 ∧
      SectorLisp.X86.loadWord (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch .ss
        ((fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodeCell mark ∧
      SectorLisp.X86.loadWord (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch .ss
        ((fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch.regs .sp+6) = SectorLisp.X86.encodePtr localEnvironment ∧
      (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
        SectorLisp.X86.loadWord (fullImageEvalApplyAnonymous9Returned auxiliary profiles before).bus.machine.arch .ss offset =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageEvalApplyAnonymous9Returned auxiliary profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstPost,firstQuiet⟩ :=
    fullCompile_eval_apply_dispatch5_events auxiliary profiles haltProfile waitProfile compiled pre entry savedFunction valuesWord
      functionBound valuesBound savedMark savedEnvironment upper platform quiet
  let middle := fullImageEvalApplyDispatch5Returned auxiliary profiles before
  let final := fullImageEvalApplyAnonymous9Returned auxiliary profiles before
  have addressBound : address < 8192 := by
    have cell : Lisp.fetch semantic.eval.data.heap (.cell address) = some (tag,functionTail) := functionCell
    have domain := firstPost.common.representation.runtime.evaluation.heap.domain address tag functionTail cell
    have capacity := firstPost.common.representation.runtime.evaluation.heap.capacity
    omega
  have high : ¬(SectorLisp.X86.encodePtr (.cell address)).toNat < 32768 := by
    change ¬(SectorLisp.X86.encodeCell address).toNat < 32768
    rw [SectorLisp.X86.encodeCell_toNat addressBound];omega
  have lambdaEntry : middle.bus.machine.arch.ip = 338 := by
    have actual := firstPost.entry;rw [if_neg high] at actual;exact actual
  obtain ⟨lastEvents,lastRun,lastCore,lastArch,lastIp,lastQuiet⟩ := fullCompile_apply_lambda4_events (before := middle)
    profiles haltProfile waitProfile compiled firstPost.common lambdaEntry platform {firstQuiet with inputs := rfl}
  have same : final.bus.machine.arch = SectorLisp.X86.applyLambda4
      (SectorLisp.X86.applyDispatch auxiliary (SectorLisp.X86.evalApplyPrep3 before.bus.machine.arch)) :=
    lastArch.trans (congrArg SectorLisp.X86.applyLambda4 firstArch)
  have post : FullImageApplyLambdaEntryPost image semantic middle.bus.machine.arch final.bus.machine.arch
      limit childReserve localEnvironment functionTail parameters := by
    rw [show final.bus.machine.arch = SectorLisp.X86.applyLambda4 middle.bus.machine.arch from lastArch]
    exact fullImage_apply_lambda_source_entry compiled firstPost.common covered lambdaEntry functionCell tailCell firstPost.functionWord
  have slot (offset : Word) : final.bus.machine.arch.regs .sp+(2+offset) = middle.bus.machine.arch.regs .sp+offset := by
    rw [post.stack,← BitVec.add_assoc,BitVec.sub_add_cancel]
  have returnWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = 440 := by
    have here : final.bus.machine.arch.regs .sp+2 = middle.bus.machine.arch.regs .sp := by rw [post.stack,BitVec.sub_add_cancel]
    rw [here]
    exact (post.callerWords _ (Nat.le_refl _) firstPost.common.room.upper).trans firstPost.returnWord
  have markNat : (middle.bus.machine.arch.regs .sp+2).toNat = (before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [firstPost.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 by rfl]
    have bound := (before.bus.machine.arch.regs .sp).isLt;omega
  have environmentNat : (middle.bus.machine.arch.regs .sp+4).toNat = (before.bus.machine.arch.regs .sp).toNat+4 := by
    rw [firstPost.stack]
    simp only [BitVec.toNat_add,show (4 : Word).toNat = 4 by rfl]
    have bound := (before.bus.machine.arch.regs .sp).isLt;omega
  have markWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+4) = SectorLisp.X86.encodeCell mark := by
    rw [show final.bus.machine.arch.regs .sp+4 = middle.bus.machine.arch.regs .sp+2 from slot 2]
    exact (post.callerWords _ (by rw [markNat,firstPost.stack];omega) (by rw [markNat];omega)).trans firstPost.savedMark
  have environmentWord : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+6) = SectorLisp.X86.encodePtr localEnvironment := by
    rw [show final.bus.machine.arch.regs .sp+6 = middle.bus.machine.arch.regs .sp+4 from slot 4]
    exact (post.callerWords _ (by rw [environmentNat,firstPost.stack];omega) (by rw [environmentNat];omega)).trans firstPost.savedEnvironment
  have stack : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 := by rw [post.stack,firstPost.stack]
  have callers : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above below
    exact (post.callerWords offset (by rw [firstPost.stack];omega) below).trans (firstPost.callerWords offset above below)
  exact ⟨_,RunControl.steps_trans firstRun lastRun,fullImageGcArchitectureCore_steps_trans firstCore lastCore,same,post,
    post.arguments.trans firstPost.valuesWord,firstPost.valuesBound,returnWord,markWord,environmentWord,stack,callers,
    {lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

end SlispCompiler.Correctness
