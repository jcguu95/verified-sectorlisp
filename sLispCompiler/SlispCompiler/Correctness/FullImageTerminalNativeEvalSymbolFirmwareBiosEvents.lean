import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageNativeEvalSymbolFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageTerminalAssocMemoryBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeBiosEvents
import SlispCompiler.Correctness.FullImageNativeAtomDispatchMiss
import SlispCompiler.Correctness.FullImageAssocMemoryBiosEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual full compiler dispatch/label5/Assoc return realizes source symbol
and empty BIOS observations on SAME event/Core/Bios execution. Every source
lookup miss is constructed,caller IP is read from RAM and SP increases2. -/
theorem fullCompile_native_eval_symbol_firmware_bios_events_terminal {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr} {symbol start : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (nonzero : symbol≠0) (symbolBound : symbol<32768)
    (symbolWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (dispatchCount+4*misses+13) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (dispatchCount+4*misses+13) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      AssemblyConcrete.Eval reader printer semantic (.atom symbol) localEnvironment semantic result [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  have keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next (.atom symbol) := symbolBound
  have atom : (before.bus.machine.arch.regs .ax).toNat<32768 := by
    rw [symbolWord]
    simp only [SectorLisp.X86.encodePtr,BitVec.toNat_ofNat]
    omega
  have machineNonzero : before.bus.machine.arch.regs .ax≠BitVec.ofNat 16 0 := by
    intro same
    have natSame := congrArg BitVec.toNat same
    rw [symbolWord] at natSame
    simp only [SectorLisp.X86.encodePtr,BitVec.toNat_ofNat] at natSame
    omega
  have miss := fullCompile_native_atom_dispatch_miss compiled atom
  have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start := quiet.cursor.trans entry
  obtain ⟨middle,dispatchCount,headEvents,headRun,headCore,headBios,headObserved,headIP,common,loaded,regs,segments,memory,words,headQuiet⟩ :=
    fullCompile_native_dispatch_miss_runtime_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre data found entry quiet.queue next miss platform quiet.toNativeReady
  have high : ¬32768≤(before.bus.machine.arch.regs .ax).toNat := by omega
  simp only [machineNonzero,high,ite_false] at headCore headBios headIP
  have middleKey : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun regs .ax).trans symbolWord
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have middleQuiet : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,misses,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,resultBound,returnIP,returnSP,finalCommon,finalData,finalWords,tailQuiet,tailMemory⟩ :=
    fullCompile_assoc_enter_return_memory_bios_events_terminal biosWorld profiles haltProfile waitProfile compiled run common loaded headIP keyBound middleKey platform middleQuiet
  have completeCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : (dispatchCount+5)+(4*misses+8)=dispatchCount+4*misses+13 := by omega
  rw [count] at completeCore completeBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,dispatchCount,misses,_,RunControl.steps_trans headRun tailRun,completeCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,
    AssemblyConcrete.Eval.symbol nonzero run,resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,finalData,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor,stub.memory_frame (tailMemory.trans memory),tailMemory.trans memory⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_eval_symbol_firmware_bios_events_terminal
