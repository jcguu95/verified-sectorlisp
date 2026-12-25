import SlispCompiler.Correctness.FullImageApply334AnonymousNativeBodyKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressMovingKeyboardBiosInterface
import SlispCompiler.Correctness.FullImageSourceEnvironmentResources
import SlispCompiler.Correctness.FullImageStackBoundaryLive
import SectorLisp.X86.RuntimeRecursiveInvariant

/- Moving-cursor cell-valued resource Apply reuses the verified original Pairlis prefix and constructs native
body Eval, preserving arbitrary source effects and BIOS observations/worlds.
Only the specific native source body implementation is a premise; no global
Eval implementation is assumed. Actual same-SP restoration
after Pairlis removes the former extra reserve; the source budget is unchanged. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_apply334_anonymous_child_resource_source_moving_keyboard_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {pairedState : Lisp.State} {before : InputControl.State Memory}
    {policy : AssemblyConcrete.StackPolicy} {limit spareReserve bodyReserve address : Nat}
    {values localEnvironment result tag functionTail parameters savedBodyTail ignored bodyTail body rest extended : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    (compiled : Full.compile text=.ok image)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (parameterCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (paired : AssemblyLisp.Pairlis semantic.eval.data parameters values localEnvironment pairedState extended)
    (currentTail : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic pairedState).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic pairedState).eval bodyTail=some (body,rest))
    (bodyBudget : SectorLisp.X86.RuntimeEvalResourceBudget policy limit (AssemblyConcrete.runtimePairlis semantic pairedState) body extended output result observations bodyReserve)
    (capacity : pairedState.next<8192)
    (child : FullImageEvalIngressSourceMovingKeyboardBiosImplementation .native image (AssemblyConcrete.runtimePairlis semantic pairedState) output
      body extended result observations worldBefore worldAfter limit (15904+max 16 bodyReserve+spareReserve) environment profiles haltProfile waitProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+max 16 bodyReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    {cursor : SectorLisp.X86.Word}
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore cursor)
    (entry : before.bus.machine.arch.ip=334)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (valuesWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.cell address))
    (_valuesBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next values)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (data : DataBytesLoaded image before.bus.machine.arch) (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell address) values localEnvironment output result observations ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧ SectorLisp.X86.PtrInHeap output.eval.data.next result ∧
      FullImageCallPre image output final.bus.machine.arch limit (15904+max 16 bodyReserve+spareReserve) extended ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageStackBoundary final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  have source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.cell address) values localEnvironment output result observations (max 16 bodyReserve) :=
    .anonymous functionCell parameterCell paired currentTail currentBody bodyBudget capacity
  have sourceApply := AssemblyConcrete.apply_stack_budget_erases (SectorLisp.X86.runtime_apply_resource_budget_erases source)
  obtain ⟨rounds,middle,prefixEvents,prefixRun,prefixCore,prefixBios,common,bodyIP,bodyWord,bodyBound,extendedWord,
    bodyTailWord,stack,returnWord,words,loaded,resumed,bodyStub,bodyKeyboard⟩ :=
    fullCompile_apply334_anonymous_native_body_keyboard_bios_events (childReserve:=15902+max 16 bodyReserve+spareReserve)
      worldBefore auxiliary profiles haltProfile waitProfile compiled pre stub keyboard entry functionWord functionBound valuesWord
      functionCell parameterCell paired currentTail currentBody (by omega) (by omega) capacity staticBound upper data platform quiet
  have restored := pre.atomic_same_sp_environment common stack (by rfl)
  obtain ⟨final,bodyCount,bodyEvents,finalCursor,bodyRun,bodyCore,bodyBios,_bodyMeaning,post,finalKeyboard⟩ :=
    child middle cursor restored bodyStub loaded bodyKeyboard bodyIP (by omega) bodyBound bodyWord
      (by rw [stack];omega) platform {resumed with inputs:=rfl}
  have returnIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := post.returnIP.trans returnWord
  have returnSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,stack]
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (post.callerWords offset (by rw [stack];omega) bounded).trans (words offset above bounded)
  have bios := SectorLisp.X86.bios_execution_append prefixBios bodyBios
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans prefixRun bodyRun,fullImageGcArchitectureCore_steps_trans prefixCore bodyCore,
    by simpa using bios,sourceApply,returnIP,returnSP,post.resultWord,post.resultBound,post.common,post.data,
    fullCompile_initial_stack_boundary compiled post.data post.common.dataSegment,callerWords,
    {post.quiet with inputs:=post.quiet.inputs.trans resumed.inputs},post.firmware,finalKeyboard⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_apply334_anonymous_child_resource_source_moving_keyboard_bios_events
