import SlispCompiler.Correctness.FullImageDispatchMissRuntimeBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuard3LiveBiosEvents
import SlispCompiler.Correctness.FullImageCompileDispatchLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-resource execution; initial heap snapshot is not an execution premise.
Aided by Muse Spark and Codex. -/
theorem fullCompile_native_dispatch_miss_runtime_live_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {start : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start)
    (miss : fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size) (before.bus.machine.arch.regs .ax)=none)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (count+(if before.bus.machine.arch.regs .ax=BitVec.ofNat 16 0 then 3 else if 32768≤(before.bus.machine.arch.regs .ax).toNat then 6 else 5)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (count+(if before.bus.machine.arch.regs .ax=BitVec.ofNat 16 0 then 3 else if 32768≤(before.bus.machine.arch.regs .ax).toNat then 6 else 5)) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if before.bus.machine.arch.regs .ax=BitVec.ofNat 16 0 then 468 else if 32768≤(before.bus.machine.arch.regs .ax).toNat then 415 else 374) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,count,headEvents,headRun,headCore,headBios,headObserved,result,headCommon,headRegs,headSegments,headMemory,headWords,headQuiet⟩ :=
    fullCompile_native_dispatch_live_bios_events biosWorld profiles haltProfile waitProfile compiled pre  found entry queue next platform ready
  rw [miss] at result
  obtain ⟨target,label,headIP⟩ := result
  have headNext : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target := headQuiet.cursor.trans headIP
  have headReady : FullImageNativeEventReady middle middle := {headQuiet.toNativeReady with inputs:=rfl}
  obtain ⟨equalTarget,notSignTarget,equalFound,notSignFound,runtimeFound,final,tailEvents,tailRun,tailCore,tailBios,arch,common,words,quiet⟩ :=
    fullCompile_label5_execution_live_bios_events biosWorld auxiliary profiles haltProfile waitProfile headCommon  compiled label headIP headQuiet.queue headNext platform headReady
  obtain ⟨rawEqual,rawNotSign⟩ := fullCompile_raw_eval_labels compiled
  rw [rawEqual] at equalFound
  have same : equalTarget=468 := (Except.ok.inj equalFound).symm
  subst equalTarget
  rw [rawNotSign] at notSignFound
  have same : notSignTarget=374 := (Except.ok.inj notSignFound).symm
  subst notSignTarget
  obtain ⟨selected,cost⟩ := fullImage_label5_test_source_selection middle.bus.machine.arch auxiliary 468 374
  rw [cost,headRegs] at tailCore tailBios
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (if before.bus.machine.arch.regs .ax=BitVec.ofNat 16 0 then 468 else if 32768≤(before.bus.machine.arch.regs .ax).toNat then 415 else 374) := by
    rw [arch]
    change BitVec.ofNat 16 (fullImageLabel5RouteTarget 468 374 (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 middle.bus.machine.arch))=_
    rw [selected,headRegs]
  have regs : final.bus.machine.arch.regs=middle.bus.machine.arch.regs := by rw [arch];rfl
  have segments : final.bus.machine.arch.segments=middle.bus.machine.arch.segments := by rw [arch];rfl
  have memory : final.bus.machine.arch.memory=middle.bus.machine.arch.memory := by rw [arch];rfl
  have completeBios := SectorLisp.X86.bios_execution_append headBios tailBios
  have completeReady := headQuiet.toNativeReady.trans quiet.toNativeReady
  exact ⟨final,count,_,RunControl.steps_trans headRun tailRun,fullImageGcArchitectureCore_steps_trans headCore tailCore,completeBios,SectorLisp.X86.bios_execution_observed completeBios,ip,common,
    regs.trans headRegs,segments.trans headSegments,memory.trans headMemory,fun offset => (words offset).trans (headWords offset),
    completeReady.fresh quiet.queue quiet.cursor⟩

end SlispCompiler.Correctness
