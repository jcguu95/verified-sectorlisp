import SlispCompiler.Correctness.FullImageEvalIngressSymbolBiosEvents
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeEvalSymbolLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_symbol_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment result : Ptr} {symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (run : AssemblyLisp.Assoc semantic.eval.data.heap (.atom symbol) localEnvironment result)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (nonzero : symbol≠0) (symbolBound : symbol<32768)
    (symbolWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount misses events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+4*misses+13) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+4*misses+13) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      AssemblyConcrete.Eval reader printer semantic (.atom symbol) localEnvironment semantic result [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next result ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨start,middle,headEvents,found,headRun,headCore,headBios,common,headIP,regs,segments,memory,words,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_live_bios_events ingress biosWorld profiles haltProfile waitProfile compiled pre boundary entry nativeReserve platform quiet
  have middleKey : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := (congrFun regs .ax).trans symbolWord
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have middleUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,dispatchCount,misses,tailEvents,tailRun,tailCore,tailBios,observed,source,resultWord,resultBound,returnIP,returnSP,finalCommon,finalWords,tailQuiet⟩ :=
    fullCompile_native_eval_symbol_live_bios_events biosWorld reader printer auxiliary profiles haltProfile waitProfile compiled run common  found headIP nonzero symbolBound middleKey middleUpper platform fresh
  have core := fullImageGcArchitectureCore_steps_trans headCore tailCore
  have bios := SectorLisp.X86.bios_execution_append headBios tailBios
  have count : ingress.guardCount+(dispatchCount+4*misses+13)=ingress.guardCount+dispatchCount+4*misses+13 := by omega
  rw [count] at core bios
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by rw [returnIP,sp];exact words _
  have ready := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  exact ⟨final,dispatchCount,misses,_,RunControl.steps_trans headRun tailRun,core,bios,SectorLisp.X86.bios_execution_observed bios,
    source,resultWord,resultBound,ip,returnSP.trans (congrArg (fun value : Word => value+2) sp),finalCommon,
    fun offset => (finalWords offset).trans (words offset),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
