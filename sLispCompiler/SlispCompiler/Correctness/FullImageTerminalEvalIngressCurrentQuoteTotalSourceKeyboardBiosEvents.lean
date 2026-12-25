import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalEvalIngressOriginalCurrentQuoteSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageTerminalEvalIngressDynamicQuoteSourceMemoryBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressOriginalCurrentQuoteSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressDynamicQuoteSourceMemoryBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Every original/dynamic current QUOTE cell, both actual Eval ingresses,
original resources and firmware. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_current_quote_total_source_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (world : SectorLisp.X86.BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve address : Nat} {localEnvironment arguments result rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell address) localEnvironment semantic result [] ∧
      FullImageEvalSourceTerminalFirmwareReturn image semantic before final limit reserve localEnvironment result ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  by_cases originalBound : address<image.initialHeap.size
  · exact fullCompile_eval_ingress_original_current_quote_source_keyboard_bios_events_terminal ingress world reader printer auxiliary
      profiles haltProfile waitProfile compiled pre stub keyboard data entry nativeReserve cell argumentCell word originalBound platform quiet
  · obtain ⟨final,dispatchCount,events,run,core,bios,meaning,post,memory⟩ :=
      fullCompile_eval_ingress_dynamic_quote_source_memory_bios_events_terminal ingress world reader printer auxiliary profiles haltProfile waitProfile
        compiled pre stub data boundary entry nativeReserve cell argumentCell word (Nat.le_of_not_gt originalBound) bounded platform quiet
    exact ⟨final,_,events,run,core,bios,meaning,post,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_current_quote_total_source_keyboard_bios_events_terminal
