import SlispCompiler.Correctness.FullImageCarFreshEvents
import SlispCompiler.Correctness.FullImageAssocValue2Events
import SlispCompiler.Correctness.FullImageNativeRetLiveExecution
import SectorLisp.X86.CarMachine

/- Actual fresh or queued CAR385 followed by real RET387; current memory only.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_car_mov_arch (st : SectorLisp.X86.State) :
    fullImageAssocValueArch st=SectorLisp.X86.car1 st := by
  exact fullImage_evcadr_mov_arch true st

theorem fullCompile_car_return_bios_events
    (world : SectorLisp.X86.BiosWorld) (queued : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment value : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=385)
    (valueWord : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr value)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x8b] else [])
    (next : before.bus.machine.prefetch.nextOffset=385+(if queued then 1 else 0))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.car2 before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageAssocValueReturned profiles before
  have first : ∃ event, RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary middle) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch middle.bus.machine.arch := by
    cases queued
    · simp only [Bool.false_eq_true,ite_false] at queue next
      have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by rw [next,entry];rfl
      exact ⟨_,fullCompile_car_fresh_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry (quiet.fresh queue cursor)⟩
    · simp only [ite_true] at queue next
      exact ⟨_,fullCompile_assoc_value_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform (quiet.queued queue next entry)⟩
  obtain ⟨event1,run1,core1⟩ := first
  have arch1 : middle.bus.machine.arch=fullImageAssocValueArch before.bus.machine.arch := fullImage_assoc_value_returned_arch profiles before
  have frame1 : middle.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      middle.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [arch1];exact ⟨rfl,rfl,rfl⟩
  have common1 : FullImageCallPre image semantic middle.bus.machine.arch limit reserve localEnvironment := by rw [arch1];exact fullImage_assoc_value_resources pre
  have ip1 : middle.bus.machine.arch.ip=387 := by rw [arch1];change before.bus.machine.arch.ip+2=387;rw [entry];rfl
  have queue1 : middle.bus.machine.prefetch.bytes=[0xc3] := rfl
  have next1 : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+1 := by rw [ip1];rfl
  have ready1 : FullImageNativeEventReady before middle :=
    ⟨rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_value_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_assoc_value_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have window := fullCompile_assoc_originalWindow compiled pre.runtimeWrites (offset:=385) (length:=3) (by decide) (by decide)
  have opcode1 : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0xc3 := by
    rw [frame1.1,frame1.2.1,ip1,pre.codeSegment];exact window 2 (by decide)
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [frame1.2.2];exact upper
  obtain ⟨final,event2,run2,core2,cpu2,bios2,arch2,returned,stack,registers,common2,words2,quiet2⟩ :=
    fullImage_native_ret_live_execution world true profiles haltProfile waitProfile common1 opcode1 queue1 next1 upper1 platform {ready1 with inputs:=rfl}
  have window1 := fullCompile_assoc_originalWindow compiled pre.runtimeWrites (offset:=385) (length:=2) (by decide) (by decide)
  have cpu1 : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch middle.bus.machine.arch := by
    rw [arch1,fullImage_car_mov_arch]
    exact fullImageConsOriginal_cpu_step window1 pre.codeSegment entry (by decide) (by decide) (by intro suffix;rfl)
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ cpu1 (.succ cpu2 (.zero _))
  have arch : final.bus.machine.arch=SectorLisp.X86.car2 before.bus.machine.arch := by rw [arch2,arch1,fullImage_car_mov_arch];rfl
  have result : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value := by
    rw [registers .ax (by decide),arch1,fullImage_assoc_value_ax];exact valueWord
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch2];exact frame1.1
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch2];exact frame1.2.1
  have data2 : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words1 (offset : Word) : SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by rw [arch1];exact fullImage_assoc_value_caller_word _ _
  refine ⟨final,_,.next run1 (.next run2 (.refl _)),cpu,.succ core1 (.succ core2 (.zero _)),
    SectorLisp.X86.bios_execution_base_steps cpu world,arch,result,?_,?_,memory,segments,common2,data2,
    (fun offset => (words2 offset).trans (words1 offset)),?_⟩
  · rw [returned,frame1.2.2];exact words1 _
  · rw [stack,frame1.2.2]
  · exact {quiet2 with inputs:=quiet2.inputs.trans ready1.inputs}

end SlispCompiler.Correctness
