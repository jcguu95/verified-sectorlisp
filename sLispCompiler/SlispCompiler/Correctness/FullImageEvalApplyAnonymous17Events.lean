import SlispCompiler.Correctness.FullImageEvalApplyAnonymous16Events
import SlispCompiler.Correctness.FullImageConsPatchResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

structure FullImageApplyNativeConsPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : ArchitecturalState) (limit reserve mark target : Nat) (p ps q qs localEnvironment functionTail : Ptr) : Prop where
  common : FullImageCallPre image semantic out limit reserve localEnvironment
  entry : out.ip = BitVec.ofNat 16 target
  argumentCar : out.regs .ax = SectorLisp.X86.encodePtr q
  parameterCar : out.regs .di = SectorLisp.X86.encodePtr p
  argumentTail : out.regs .si = SectorLisp.X86.encodePtr qs
  parameterTail : SectorLisp.X86.loadWord out .ss (out.regs .sp+2) = SectorLisp.X86.encodePtr ps
  returnWord : SectorLisp.X86.loadWord out .ss (out.regs .sp) = 358
  functionTail : SectorLisp.X86.loadWord out .ss (out.regs .sp+4) = SectorLisp.X86.encodePtr functionTail
  evalReturn : SectorLisp.X86.loadWord out .ss (out.regs .sp+6) = 440
  savedMark : SectorLisp.X86.loadWord out .ss (out.regs .sp+8) = SectorLisp.X86.encodeCell mark
  savedEnvironment : SectorLisp.X86.loadWord out .ss (out.regs .sp+10) = SectorLisp.X86.encodePtr localEnvironment
  stack : out.regs .sp = before.regs .sp-2-2-2
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
    SectorLisp.X86.loadWord out .ss offset = SectorLisp.X86.loadWord before .ss offset

/-- The actual patch writes no RAM and preserves every source/caller fact. -/
theorem FullImageApplyFirstConsPost.native_frame {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : ArchitecturalState} {middle final : InputControl.State Memory} {limit reserve mark target : Nat}
    {p ps q qs localEnvironment functionTail : Ptr}
    (post : FullImageApplyFirstConsPost image semantic before middle.bus.machine.arch limit reserve mark p ps q qs localEnvironment functionTail)
    (frame : FullImageNativeJumpFrame middle final) (entry : final.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    FullImageApplyNativeConsPost image semantic before final.bus.machine.arch limit reserve mark target p ps q qs localEnvironment functionTail := by
  have sp := congrFun frame.regs SectorLisp.X86.Reg.sp
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+offset) =
      SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp+offset) := by
    rw [sp];exact frame.stackWord _
  have zero : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) =
      SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp) := by
    rw [sp];exact frame.stackWord _
  exact ⟨post.common.native_jump_frame frame,entry,(congrFun frame.regs .ax).trans post.argumentCar,
    (congrFun frame.regs .di).trans post.parameterCar,(congrFun frame.regs .si).trans post.argumentTail,
    (words 2).trans post.parameterTail,zero.trans post.returnWord,(words 4).trans post.functionTail,
    (words 6).trans post.evalReturn,(words 8).trans post.savedMark,(words 10).trans post.savedEnvironment,
    sp.trans post.stack,fun offset above bounded => (frame.stackWord offset).trans (post.callerWords offset above bounded)⟩

/-- Seventeen genuine event/Core instructions435→nativeCons label6 retain
source arguments and all caller words. Compilation derives the patch target. -/
theorem fullCompile_eval_apply_anonymous17_events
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
    (covered : 6+childReserve ≤ reserve)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address) = some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail = some (parameters,bodyTail))
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap values = some (q,qs))
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final events,
      lookupLabel image.labels 6 = .ok target ∧ target+6 ≤ 65536 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 17 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageApplyNativeConsPost image semantic before.bus.machine.arch final.bus.machine.arch
        limit childReserve mark target p ps q qs localEnvironment functionTail ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨firstEvents,firstRun,firstCore,firstPost,firstQuiet⟩ :=
    fullCompile_eval_apply_anonymous16_events auxiliary parameterAuxiliary profiles haltProfile waitProfile compiled pre entry
      savedFunction valuesWord functionBound valuesBound savedMark savedEnvironment upper covered
      functionCell tailCell parameterCell argumentCell platform quiet
  let middle := fullImageEvalApplyAnonymous16Returned auxiliary parameterAuxiliary profiles before
  obtain ⟨target,final,event,found,bound,lastRun,lastCore,lastCommon,lastEntry,lastQuiet,lastFrame⟩ :=
    fullCompile_cons_patch_common_events (before := middle) profiles haltProfile waitProfile compiled firstPost.common firstPost.entry
      platform {firstQuiet with inputs := rfl}
  have post := firstPost.native_frame lastFrame lastEntry
  exact ⟨target,final,_,found,bound,RunControl.steps_trans firstRun (.next lastRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans firstCore (.succ lastCore (.zero _)),post,
    {lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

end SlispCompiler.Correctness
