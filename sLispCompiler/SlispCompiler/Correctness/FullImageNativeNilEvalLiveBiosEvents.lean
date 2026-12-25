import SlispCompiler.Correctness.FullImageNativeNilEvalBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuard3LiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageNilRetLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-resource execution; initial heap snapshot is not an execution premise.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_nil_eval_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve start : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext)
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (nil : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (dispatchCount+4) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (dispatchCount+4) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      AssemblyConcrete.Eval reader printer semantic (.atom 0) localEnvironment semantic (.atom 0) [] ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have zero : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 0 := nil
  have atom : (before.bus.machine.arch.regs .ax).toNat<32768 := by rw [zero];decide
  have miss := fullCompile_native_atom_dispatch_miss compiled atom
  have next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start := quiet.cursor.trans entry
  obtain ⟨middle,dispatchCount,headEvents,headRun,headCore,headBios,headObserved,headIP,common,regs,segments,memory,words,headQuiet⟩ :=
    fullCompile_native_dispatch_miss_runtime_live_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled pre  found entry quiet.queue next miss platform quiet.toNativeReady
  simp only [zero,ite_true] at headCore headBios headIP
  have ip : middle.bus.machine.arch.ip=468 := headIP
  have sp : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := congrFun regs .sp
  have headUpper : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp];exact upper
  have headFresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨final,event,tailRun,tailCore,tailBios,arch,returnIP,returnSP,returnRegs,finalCommon,finalWords,tailQuiet⟩ :=
    fullCompile_nil_ret_live_bios_events biosWorld profiles haltProfile waitProfile compiled common  ip headUpper platform headFresh
  have finalIP : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnIP,sp];exact words _
  have finalRegs (reg : SectorLisp.X86.Reg) (distinct : reg≠SectorLisp.X86.Reg.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (returnRegs reg distinct).trans (congrFun regs reg)
  have completeReady := headQuiet.toNativeReady.trans tailQuiet.toNativeReady
  have bios : SectorLisp.X86.BiosExecution (dispatchCount+4) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa [Nat.add_assoc] using SectorLisp.X86.bios_execution_append headBios tailBios
  exact ⟨final,dispatchCount,_,RunControl.steps_trans headRun (.next tailRun (.refl _)),
    by simpa only [Nat.add_assoc] using fullImageGcArchitectureCore_steps_trans headCore (.succ tailCore (.zero _)),
    bios,SectorLisp.X86.bios_execution_observed bios,.nil _ _,(finalRegs .ax (by decide)).trans nil,finalIP,returnSP.trans (congrArg (fun value : Word => value+2) sp),finalRegs,
    finalCommon,fun offset => (finalWords offset).trans (words offset),completeReady.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
