import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageTerminalQuoteTailFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageQuoteTailFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvalCellBranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageTerminalSourceReturn

/- The genuine 422/385/387 QUOTE branch returns the represented source value,
with original resources and firmware. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_runtime_quote_source_firmware_bios_events_terminal
    (world : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext)
    (printer : AssemblyPrinter.PrintContext) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve node : Nat}
    {localEnvironment arguments result rest : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=422)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic.eval arguments=some (result,rest))
    (argumentWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments)
    (quoteFlag : before.bus.machine.arch.flags.zero=true)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      AssemblyConcrete.Eval reader printer semantic (.cell node) localEnvironment semantic result [] ∧
      FullImageEvalSourceTerminalFirmwareReturn image semantic before final limit reserve localEnvironment result ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨middle,event,headRun,headCore,headBios,arch,ip,regs,segments,memory,flags,common,words,resumed⟩ :=
    fullCompile_eval_quote_branch_live_bios_events world profiles haltProfile waitProfile compiled pre entry platform quiet
  have quoteEntry : middle.bus.machine.arch.ip=385 := by simpa [quoteFlag] using ip
  have loaded : DataBytesLoaded image middle.bus.machine.arch := by
    intro i byte found;rw [memory];exact data i byte found
  have fields := SectorLisp.X86.assembly_fetch_words common.representation.runtime.evaluation argumentCell
  have value : SectorLisp.X86.loadWord middle.bus.machine.arch .ds (middle.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr result := by
    rw [congrFun regs .di,argumentWord];exact fields.2.1
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,returnIP,returnSP,si,finalCommon,tailWords,tailQuiet,firmware,finalData,finalMemory⟩ :=
    fullCompile_quote_tail_firmware_bios_events_terminal world profiles haltProfile waitProfile compiled common (stub.memory_frame memory)
      loaded value quoteEntry platform {resumed with inputs:=rfl}
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact words _
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [returnSP,sp]
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,_,RunControl.Steps.next headRun tailRun,
    SectorLisp.X86.ArchitectureCore.Steps.succ headCore tailCore,by simpa using bios,
    AssemblyConcrete.Eval.quoted cell argumentCell,
    ⟨⟨resultWord,fields.1.1,caller,stack,finalCommon,finalData,fun offset _ _ => (tailWords offset).trans (words offset),
      {tailQuiet with inputs:=tailQuiet.inputs.trans resumed.inputs}⟩,firmware⟩,finalMemory.trans memory⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_runtime_quote_source_firmware_bios_events_terminal
