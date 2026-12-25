import SlispCompiler.Correctness.FullImageReaderConsGuardSteps
import SlispCompiler.Correctness.FullImageExecutionControlFrame
import SlispCompiler.Correctness.FullImageConsHeapCmpFlags
import SlispCompiler.Correctness.FullImageConsHeapTailExecution

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/- Actual heap CMP/JA/E9 uses the live FFFE word, without initial-data, fixed
   boundary or DX environment role. Aided by Muse Spark and Codex. -/
theorem fullCompile_reader_cons_heap_guard3_source_events {text : String} {image : Image} {target start : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (world : SectorLisp.X86.BiosWorld)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (safe : (before.bus.machine.arch.regs .cx).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 start)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧ final.bus.machine.arch.ip = BitVec.ofNat 16 (start+12) ∧
      final.bus.machine.arch.regs = before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageConsHeapCmpReturned profiles (BitVec.ofNat 16 start) before
  have run1 := fullCompile_cons_heap_cmp_event_step profiles haltProfile waitProfile compiled pre.nativeCode pre.codeSegment found location
    quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core1 := fullCompile_cons_heap_cmp_returned_core profiles before compiled pre.nativeCode pre.codeSegment found location entry
  obtain ⟨arch1,prefetch1,regs1,segments1,memory1,ip1,world1,inputs1⟩ := fullImageCons_heap_cmp_returned_frame profiles (BitVec.ofNat 16 start) before
  obtain ⟨owner1,running1,reset1,phase1,idle1,ack1,lock1,nmi1,trap1⟩ := fullImageCons_heap_cmp_returned_control profiles (BitVec.ofNat 16 start) before
  have direction1 : middle.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction := by rw [arch1];rfl
  have common1 := pre.readonly_control memory1 segments1 regs1 direction1
  have ip : middle.bus.machine.arch.ip = BitVec.ofNat 16 (start+4) := ip1.trans (by rw [entry];exact BitVec.ofNat_add_ofNat start 4)
  have carry : middle.bus.machine.arch.flags.carry=true ∨ middle.bus.machine.arch.flags.zero=true := by
    rw [arch1,fullImageCons_heap_cmp_arch]
    by_cases smaller : (before.bus.machine.arch.regs .cx).toNat<(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat
    · left; exact (nativeCons_heapCmp_carry before.bus.machine.arch).mpr smaller
    · right
      have equal : before.bus.machine.arch.regs .cx=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
        apply BitVec.eq_of_toNat_eq;omega
      change ((before.bus.machine.arch.regs .cx-SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe)==0)=true
      rw [equal,BitVec.sub_self];rfl
  obtain ⟨queue1,cursor1⟩ := fullCompile_cons_heap_cmp_returned_queue profiles before compiled pre.nativeCode pre.codeSegment found location
  have bound := (fullCompile_cons_heap_code compiled pre.nativeCode pre.codeSegment found location).1
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have alignment := fullImageCode_alignment before.bus.machine start fixed (by omega)
  have queue : middle.bus.machine.prefetch.bytes = if start%2=0 then [] else [0x77] := by
    by_cases even : start%2=0 <;> simpa [alignment,even] using queue1
  have cursor : middle.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (start+4+(if start%2=0 then 0 else 1)) := by
    by_cases even : start%2=0 <;> simpa [alignment,even] using cursor1
  have grant1 := fullImageCons_heap_cmp_returned_noGrant profiles (BitVec.ofNat 16 start) before quiet.unlocked quiet.noGrant
  have decision1 := fullImageCons_heap_cmp_returned_decision profiles (BitVec.ofNat 16 start) before quiet.noNmi quiet.noIntr quiet.noTrap
  obtain ⟨final,lastEvents,lastRun,lastCore,lastArch,regs2,segments2,memory2,flags2,world2,inputs2,queue2,cursor2,ip2,
    return2,words2,owner2,running2,reset2,phase2,idle2,ack2,lock2,nmi2,trap2,grant2,decision2⟩ :=
    fullCompile_cons_heap_tail2_event_execution (before := middle) profiles haltProfile waitProfile compiled common1.nativeCode common1.codeSegment found location
      queue cursor (owner1.trans quiet.owner) platform (world1.trans memory1.symm) running1
      (by rw [inputs1];exact quiet.noReset) (reset1.trans quiet.previousReset) (phase1.trans quiet.boundary)
      (idle1.trans quiet.idle) (ack1.trans quiet.acknowledge) decision1 ip carry lock1 grant1
      (nmi1.trans quiet.noNmi) (by rw [inputs1];exact quiet.noIntr) (trap1.trans quiet.noTrap)
  have common2 := common1.readonly_control memory2 segments2 regs2 (congrArg SectorLisp.X86.Flags.direction flags2)
  have words (offset : Word) := (words2 offset).trans (fullImageCons_heap_cmp_returned_stack_word profiles (BitVec.ofNat 16 start) before offset)
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := world2.trans memory2.symm,inputs := inputs2.trans inputs1,queue := queue2,cursor := cursor2.trans ip2.symm,
    owner := owner2,running := running2,noReset := by rw [inputs2,inputs1];exact quiet.noReset,
    previousReset := reset2,boundary := phase2,idle := idle2,acknowledge := ack2,unlocked := lock2,noNmi := nmi2,
    noIntr := by rw [inputs2,inputs1];exact quiet.noIntr,noTrap := trap2,noGrant := grant2,decision := decision2 }
  obtain ⟨base,bytes⟩ := fullCompile_reader_cons_heap_guard_bytes compiled found
  obtain ⟨_,canonicalBios,_,_,_,_,_,_,_⟩ := fullCompile_reader_cons_heap_guard_live compiled pre keyboard
    (by simpa only [location] using base) (by simpa only [location] using bytes) entry safe
  have finalArch : final.bus.machine.arch=fullImageReaderConsHeapGuardReady before.bus.machine.arch := by
    rw [lastArch,arch1,fullImageCons_heap_cmp_arch,fullImageCons_heap_tail_arch,fullImageCons_heap_tail_arch]
    rfl
  have memory := memory2.trans memory1
  exact ⟨final,_,RunControl.Steps.next run1 lastRun,.succ core1 lastCore,finalArch.symm ▸ canonicalBios,
    common2,keyboard.memory_frame memory,ip2,regs2.trans regs1,segments2.trans segments1,memory,words,resumed⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_heap_guard3_source_events
