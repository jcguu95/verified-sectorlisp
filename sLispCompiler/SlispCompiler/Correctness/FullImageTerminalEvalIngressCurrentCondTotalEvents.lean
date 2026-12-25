import SlispCompiler.Correctness.FullImageTerminalEvalIngressDynamicCondEvents
import SlispCompiler.Correctness.FullImageTerminalEvalIngressOriginalCondEvents
import SlispCompiler.Correctness.FullImageTerminalEvconInterface
import SlispCompiler.Correctness.FullImageEvalIngressOriginalCurrentCondChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressCondChildResourceSourceMovingKeyboardBiosEvents
/- Moving-cursor adaptation: the actual Evcon child cursor is propagated
   through every original silent dispatch/guard prefix. Original source
   reserves, caller and firmware returns are unchanged.
   Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both current COND ingresses, all original/dynamic cells and all actual native
guard outcomes retain original source resources and firmware under their
specific Evcon child duty. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_current_cond_child_resource_source_moving_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit spareReserve sourceReserve address : Nat}
    {localEnvironment clauses result : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (source : SectorLisp.X86.RuntimeEvconResourceBudget policy limit semantic clauses localEnvironment output result observations sourceReserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (child : FullImageEvconLocalResourceMovingTerminalKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      semantic output clauses localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ semantic (.cell address) localEnvironment output result observations ∧
      FullImageEvalSourceTerminalFirmwareReturn image output before final limit (15904+sourceReserve+spareReserve) localEnvironment result ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  by_cases original : address<image.initialHeap.size
  · exact fullCompile_eval_ingress_original_current_cond_child_resource_source_moving_keyboard_bios_events_terminal ingress worldBefore worldAfter auxiliary profiles haltProfile waitProfile
      compiled source observed invariant child pre stub keyboard data entry cell expressionWord original platform quiet
  · have dynamic : image.initialHeap.size≤address := by omega
    obtain ⟨final,dispatchCount,clauseCount,events,finalCursor,run,core,bios,meaning,post,loaded,finalKeyboard⟩ :=
      fullCompile_eval_ingress_dynamic_cond_child_resource_source_moving_keyboard_bios_events_terminal ingress worldBefore worldAfter auxiliary profiles haltProfile waitProfile
        compiled source observed invariant child pre stub keyboard data entry cell expressionWord dynamic bounded platform quiet
    exact ⟨final,_,events,finalCursor,run,core,bios,meaning,post,loaded,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_current_cond_child_resource_source_moving_keyboard_bios_events_terminal
