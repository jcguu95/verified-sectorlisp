import SlispCompiler.Correctness.FullImageEvalCondCompareBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual CMP424 and natural queuedJE427 derive both COND/Apply targets
from AX. The fallthrough queue is the genuine speculative PUSH DX byte. -/
theorem fullCompile_eval_cond_dispatch_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=424)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=(if (before.bus.machine.arch.regs .ax-18)==0 then 390 else 429) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (if (before.bus.machine.arch.regs .ax-18)==0 then FullImageGcRecursiveEventQuiet before final
        else FullImagePairlisQueuedQuiet before final 0x52 429 430) := by
  obtain ⟨middle,event1,run1,core1,bios1,ip1,zero1,regs1,segments1,memory1,common1,loaded1,words1,quiet1⟩ :=
    fullCompile_eval_cond_compare_bios_events biosWorld profiles haltProfile waitProfile compiled pre data entry platform quiet
  have queued : FullImagePairlisQueuedQuiet middle middle 0x74 427 428 := {quiet1 with inputs:=rfl}
  obtain ⟨final,event2,run2,core2,bios2,arch2,ip2,regs2,segments2,memory2,flags2,common2,loaded2,words2,quiet2⟩ :=
    fullCompile_eval_cond_branch_bios_events biosWorld profiles haltProfile waitProfile compiled common1 loaded1 ip1 platform queued
  have ip : final.bus.machine.arch.ip=(if (before.bus.machine.arch.regs .ax-18)==0 then 390 else 429) := by rw [ip2,zero1]
  have zero : final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) := by rw [flags2,zero1]
  have returnedQuiet : if (before.bus.machine.arch.regs .ax-18)==0 then FullImageGcRecursiveEventQuiet before final
      else FullImagePairlisQueuedQuiet before final 0x52 429 430 := by
    rw [zero1] at quiet2
    cases flag : ((before.bus.machine.arch.regs .ax-18)==0)
    · simp only [flag,Bool.false_eq_true,↓reduceIte] at quiet2 ⊢
      have ready := quiet1.toNativeReady.trans quiet2.toNativeReady
      exact ready.queued quiet2.queue quiet2.cursor quiet2.entry
    · simp only [flag,↓reduceIte] at quiet2 ⊢
      have ready := quiet1.toNativeReady.trans quiet2.toNativeReady
      exact ready.fresh quiet2.queue quiet2.cursor
  have bios : SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append bios1 bios2
  exact ⟨final,_,RunControl.Steps.next run1 (.next run2 (.refl _)),
    SectorLisp.X86.ArchitectureCore.Steps.succ core1 (.succ core2 (.zero _)),bios,ip,regs2.trans regs1,segments2.trans segments1,
    memory2.trans memory1,zero,common2,loaded2,fun offset => (words2 offset).trans (words1 offset),returnedQuiet⟩

end SlispCompiler.Correctness
