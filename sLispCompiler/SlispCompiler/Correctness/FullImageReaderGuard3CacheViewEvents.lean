import SlispCompiler.Correctness.FullImageReaderGuardTailCpuEvents
import SlispCompiler.Correctness.FullImageStackBoundaryLive
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageExecutionControlFrame

/- Actual READ9 execution with no fixed DX role. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_reader_guard3_cache_view_events {text : String} {image : Image} {target : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {cache : Word} {scratch : Nat} {token : List Byte}
    {limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (window : image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9 =
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8))
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=3 ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧ final.bus.machine.arch.ip = BitVec.ofNat 16 (target+12) ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  let middle := fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before
  have run1 := fullImage_reader_guard_cmp_event_step profiles haltProfile waitProfile compiled pre.nativeCode pre.codeSegment window
    quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core1 := fullImage_reader_guard_cmp_returned_cpu profiles before compiled pre.nativeCode pre.codeSegment window entry
  obtain ⟨arch1,prefetch1,regs1,segments1,memory1,ip1,world1,inputs1⟩ := fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before
  obtain ⟨owner1,running1,reset1,phase1,idle1,ack1,lock1,nmi1,trap1⟩ := fullImageGc_guard_cmp_returned_control profiles (BitVec.ofNat 16 target) before
  have direction1 : middle.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction := by rw [arch1];rfl
  have common1 : FullImageExecutionPre image semantic (SectorLisp.X86.setReg middle.bus.machine.arch .bp cache) limit reserve := pre.readonly_control memory1 segments1
    (congrArg (fun regs : SectorLisp.X86.Reg→Word => fun reg => if reg=SectorLisp.X86.Reg.bp then cache else regs reg) regs1) direction1
  have ip : middle.bus.machine.arch.ip = BitVec.ofNat 16 (target+4) := ip1.trans (by rw [entry];exact BitVec.ofNat_add_ofNat target 4)
  have carry : middle.bus.machine.arch.flags.carry=false := by
    rw [arch1]
    change decide ((before.bus.machine.arch.regs .sp).toNat < (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat)=false
    exact decide_eq_false (by omega)
  obtain ⟨queue1,cursor1⟩ := fullImage_reader_guard_cmp_returned_queue profiles before compiled pre.nativeCode pre.codeSegment window
  have bound := (fullImage_reader_guard_code compiled pre.nativeCode pre.codeSegment window).1
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have alignment := fullImageCode_alignment before.bus.machine target fixed (by omega)
  have queue : middle.bus.machine.prefetch.bytes = if target%2=0 then [] else [0x72] := by
    by_cases even : target%2=0 <;> simpa [alignment,even] using queue1
  have cursor : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+4+(if target%2=0 then 0 else 1)) := by
    by_cases even : target%2=0 <;> simpa [alignment,even] using cursor1
  have grant1 := fullImageGc_guard_cmp_returned_noGrant profiles (BitVec.ofNat 16 target) before quiet.unlocked quiet.noGrant
  have decision1 := fullImageGc_guard_cmp_returned_decision profiles (BitVec.ofNat 16 target) before quiet.noNmi quiet.noIntr quiet.noTrap
  obtain ⟨final,lastEvents,lastRun,lastLength,lastCore,lastArch,regs2,segments2,memory2,flags2,world2,inputs2,queue2,cursor2,ip2,
    return2,words2,owner2,running2,reset2,phase2,idle2,ack2,lock2,nmi2,trap2,grant2,decision2⟩ :=
    fullImage_reader_guard_tail2_cpu_event_execution (before := middle) profiles haltProfile waitProfile compiled common1.nativeCode common1.codeSegment window
      queue cursor (owner1.trans quiet.owner) platform (world1.trans memory1.symm) running1
      (by rw [inputs1];exact quiet.noReset) (reset1.trans quiet.previousReset) (phase1.trans quiet.boundary)
      (idle1.trans quiet.idle) (ack1.trans quiet.acknowledge) decision1 ip carry lock1 grant1
      (nmi1.trans quiet.noNmi) (by rw [inputs1];exact quiet.noIntr) (trap1.trans quiet.noTrap)
  have common2 : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve := common1.readonly_control memory2 segments2
    (congrArg (fun regs : SectorLisp.X86.Reg→Word => fun reg => if reg=SectorLisp.X86.Reg.bp then cache else regs reg) regs2)
    (congrArg SectorLisp.X86.Flags.direction flags2)
  have words (offset : Word) := (words2 offset).trans (fullImageGc_guard_cmp_returned_stack_word profiles (BitVec.ofNat 16 target) before offset)
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := world2.trans memory2.symm,inputs := inputs2.trans inputs1,queue := queue2,cursor := cursor2.trans ip2.symm,
    owner := owner2,running := running2,noReset := by rw [inputs2,inputs1];exact quiet.noReset,
    previousReset := reset2,boundary := phase2,idle := idle2,acknowledge := ack2,unlocked := lock2,noNmi := nmi2,
    noIntr := by rw [inputs2,inputs1];exact quiet.noIntr,noTrap := trap2,noGrant := grant2,decision := decision2 }
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := .succ core1 lastCore
  have memory := memory2.trans memory1
  have finalSegments := segments2.trans segments1
  have tokenFinal : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,finalSegments];exact tokenRep.bytes i inside
    · rw [memory,finalSegments];exact tokenRep.terminator
  exact ⟨final,_,RunControl.Steps.next run1 lastRun,by simp only [List.length_cons,lastLength],cpu,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,common2,tokenFinal,ip2,
    regs2.trans regs1,segments2.trans segments1,memory,words,resumed,keyboard.memory_frame memory⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_reader_guard3_cache_view_events
