import SlispCompiler.Correctness.FullImageNativeEvalSymbolBiosEvents
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageAssocEnterReturnLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_eval_symbol_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr} {symbol start : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (nonzero : symbol≠0) (symbolBound : symbol<32768)
    (symbolWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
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
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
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
  obtain ⟨middle,dispatchCount,headEvents,headRun,headCore,headBios,headObserved,headIP,common,regs,segments,memory,words,headQuiet⟩ :=
    fullCompile_native_dispatch_miss_runtime_live_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre  found entry quiet.queue next miss platform quiet.toNativeReady
  have high : ¬32768≤(before.bus.machine.arch.regs .ax).toNat := by omega
  simp only [machineNonzero,high,ite_false] at headCore headBios headIP
  have middleKey : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun regs .ax).trans symbolWord
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have middleQuiet : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,misses,tailEvents,tailRun,tailCore,tailBios,observed,resultWord,resultBound,returnIP,returnSP,finalCommon,finalWords,tailQuiet⟩ :=
    fullCompile_assoc_enter_return_live_bios_events biosWorld profiles haltProfile waitProfile compiled run common  headIP keyBound middleKey middleUpper platform middleQuiet
  have completeCore := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : (dispatchCount+5)+(4*misses+8)=dispatchCount+4*misses+13 := by omega
  rw [count] at completeCore completeBios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,dispatchCount,misses,_,RunControl.steps_trans headRun tailRun,completeCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,
    AssemblyConcrete.Eval.symbol nonzero run,resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),
    finalCommon,fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
