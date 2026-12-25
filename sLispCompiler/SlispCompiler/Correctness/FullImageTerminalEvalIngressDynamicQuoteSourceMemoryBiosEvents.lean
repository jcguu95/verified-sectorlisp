import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalRuntimeQuoteSourceFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressDynamicCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageRuntimeQuoteSourceFirmwareBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both actual ingresses and dynamic QUOTE dispatch retain the original source
caller, resources and BIOS firmware. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_dynamic_quote_source_memory_bios_events_terminal
    (ingress : FullImageEvalIngress) (world : SectorLisp.X86.BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve address : Nat} {localEnvironment arguments result rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (dynamic : image.initialHeap.size≤address) (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+13) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+13) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell address) localEnvironment semantic result [] ∧
      FullImageEvalSourceTerminalFirmwareReturn image semantic before final limit reserve localEnvironment result ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨middle,dispatchCount,headEvents,headRun,headCore,headBios,headObserved,headIP,functionWord,functionBound,
    argumentWord,argumentBound,quoteFlag,common,headBoundary,headSP,headWords,headQuiet,headData,headStub,headMemory⟩ :=
    fullCompile_eval_ingress_dynamic_cell_header_firmware_bios_events ingress world auxiliary profiles haltProfile waitProfile compiled
      pre stub data boundary entry nativeReserve cell word dynamic bounded platform quiet
  have isQuote : middle.bus.machine.arch.flags.zero=true := by simpa [SectorLisp.X86.encodePtr] using quoteFlag
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,meaning,post,memory⟩ :=
    fullCompile_runtime_quote_source_firmware_bios_events_terminal world reader printer profiles haltProfile waitProfile compiled common
      headStub headData headIP cell argumentCell argumentWord isQuote platform {headQuiet with inputs:=rfl}
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,headSP];exact headWords _
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,headSP]
  have core := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : ingress.guardCount+dispatchCount+10+3=ingress.guardCount+dispatchCount+13 := by omega
  rw [count] at core bios
  exact ⟨final,dispatchCount,_,RunControl.steps_trans headRun tailRun,core,by simpa using bios,meaning,
    ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,
      fun offset above bounded => (post.callerWords offset (by rw [headSP];exact above) bounded).trans (headWords offset),
      {post.quiet with inputs:=post.quiet.inputs.trans headQuiet.inputs}⟩,post.firmware⟩,memory.trans headMemory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_dynamic_quote_source_memory_bios_events_terminal
