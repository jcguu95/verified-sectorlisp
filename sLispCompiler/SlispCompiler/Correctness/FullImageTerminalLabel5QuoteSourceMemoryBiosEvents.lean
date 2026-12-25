import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalRuntimeQuoteSourceFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageLabel5SourceSelection
import SlispCompiler.Correctness.FullImageEvalCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageRuntimeQuoteSourceFirmwareBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The genuine negative-cell label5 route executes QUOTE and returns the source
value with original resources and firmware. Aided by Muse Spark and Codex. -/
theorem fullCompile_label5_quote_source_memory_bios_events_terminal
    (world : SectorLisp.X86.BiosWorld)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve address site : Nat} {localEnvironment arguments result rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 5=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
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
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨equalTarget,notSignTarget,equalFound,notSignFound,runtimeFound,routed,routeEvents,routeRun,routeCore,routeBios,
    routeArch,routeCommon,routeWords,routeQuiet⟩ :=
    fullCompile_label5_execution_live_bios_events world auxiliary profiles haltProfile waitProfile pre compiled found entry quiet.queue
      (quiet.cursor.trans entry) platform quiet.toNativeReady
  have number : 32768+4*address<65536 := by omega
  have negative : 32768≤(before.bus.machine.arch.regs .ax).toNat := by
    rw [word];simp [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt number]
  have nonzero : before.bus.machine.arch.regs .ax≠BitVec.ofNat 16 0 := by
    intro same;have value := congrArg BitVec.toNat same;simp only [BitVec.toNat_ofNat] at value;omega
  obtain ⟨target,count⟩ := fullImage_label5_test_source_selection before.bus.machine.arch auxiliary equalTarget notSignTarget
  simp only [nonzero,negative,ite_false,ite_true] at target count
  rw [target] at routeArch
  rw [count] at routeCore routeBios
  have routeIP : routed.bus.machine.arch.ip=415 := by rw [routeArch];rfl
  have routeWord : routed.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) := by rw [routeArch];exact word
  have routeSP : routed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [routeArch];rfl
  have routeMemory : routed.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [routeArch];rfl
  have routeData : DataBytesLoaded image routed.bus.machine.arch := by intro i byte found;rw [routeMemory];exact data i byte found
  obtain ⟨header,headerEvents,headerRun,headerCore,headerBios,headerArch,headerPost,headerCommon,headerData,headerStub,headerSP,
    headerMemory,headerWords,headerQuiet⟩ :=
    fullCompile_eval_cell_header_firmware_bios_events world profiles haltProfile waitProfile compiled routeCommon
      (stub.memory_frame routeMemory) routeData routeIP cell routeWord platform {routeQuiet with inputs:=rfl}
  have isQuote : header.bus.machine.arch.flags.zero=true := by
    simpa [SectorLisp.X86.encodePtr] using headerPost.quoteFlag
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,meaning,post,memory⟩ :=
    fullCompile_runtime_quote_source_firmware_bios_events_terminal world reader printer profiles haltProfile waitProfile compiled
      headerCommon headerStub headerData headerPost.entry cell argumentCell headerPost.argumentWord isQuote platform {headerQuiet with inputs:=rfl}
  have sp : header.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := headerSP.trans routeSP
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,sp];exact (headerWords _).trans (routeWords _)
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,sp]
  have bios := SectorLisp.X86.bios_execution_append routeBios (SectorLisp.X86.bios_execution_append headerBios tailBios)
  exact ⟨final,_,_,RunControl.steps_trans routeRun (RunControl.steps_trans headerRun tailRun),
    fullImageGcArchitectureCore_steps_trans routeCore (fullImageGcArchitectureCore_steps_trans headerCore tailCore),
    by simpa using bios,meaning,
    ⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,
      fun offset above bounded => (post.callerWords offset (by rw [sp];exact above) bounded).trans ((headerWords offset).trans (routeWords offset)),
      {post.quiet with inputs:=post.quiet.inputs.trans (headerQuiet.inputs.trans routeQuiet.inputs)}⟩,post.firmware⟩,(memory.trans headerMemory).trans routeMemory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_label5_quote_source_memory_bios_events_terminal
