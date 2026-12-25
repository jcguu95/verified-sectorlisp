import SlispCompiler.Correctness.FullImagePrintRouteLoaded

/- Real PRINT sign branch and naturally retained skip opcode.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_print_sign_branch_ip {st : ArchitecturalState} {target : Nat}
    (entry : st.ip=BitVec.ofNat 16 (target+14)) :
    (SectorLisp.X86.RuntimeCore.execute false (FullImageShortBranchKind.sign.coreInstruction 3) 2 st).ip=
      BitVec.ofNat 16 (target+(if st.flags.sign then 19 else 16)) := by
  rw [← fullImage_short_branch_arch 3 .sign st]
  change (if st.flags.sign then st.ip+2+3 else st.ip+2)=_
  have add2 (n : Nat) : (BitVec.ofNat 16 n : Word)+2=BitVec.ofNat 16 (n+2) := BitVec.ofNat_add_ofNat n 2
  have add3 (n : Nat) : (BitVec.ofNat 16 n : Word)+3=BitVec.ofNat 16 (n+3) := BitVec.ofNat_add_ofNat n 3
  cases sf : st.flags.sign
  · simp only [sf,Bool.false_eq_true,ite_false]
    rw [entry,add2]
  · simp only [sf,ite_true]
    rw [entry,add2,add3]

theorem fullCompile_print_sign_consumed_queue (queued : Bool)
    {text : String} {image : Image} {target : Nat} {machine : Machine}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 10=.ok target)
    (oddQueued : queued=true → (target+14)%2=1) :
    (fullImageShortBranchConsumed queued machine (target+14)).prefetch.bytes=
      (if (target+14)%2=0 then [] else [0xe9]) ∧
    (fullImageShortBranchConsumed queued machine (target+14)).prefetch.nextOffset=
      BitVec.ofNat 16 (target+(if (target+14)%2=0 then 16 else 17)) := by
  obtain ⟨bound,skip,cell,atom⟩ := fullCompile_print_route_jumps_loaded compiled code found
  have fixed : machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have byte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+16)))=0xe9 := by
    rw [cs]
    exact skip 0 _ (by rfl)
  have pair := fullImageCode_word_bytes machine (target+15) fixed (by omega)
  have high : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+15)))=0xe9 := by
    simpa [Nat.add_assoc] using pair.2.trans byte
  have add1 : (BitVec.ofNat 16 (target+14) : Word)+1=BitVec.ofNat 16 (target+15) := BitVec.ofNat_add_ofNat (target+14) 1
  have add2 (n : Nat) : (BitVec.ofNat 16 n : Word)+2=BitVec.ofNat 16 (n+2) := BitVec.ofNat_add_ofNat n 2
  cases queued
  · simp only [fullImageShortBranchConsumed,Bool.false_eq_true,ite_false]
    by_cases even : (target+14)%2=0
    · simp only [even,ite_true,fullImageFreshTwoConsumed]
      exact ⟨True.intro,add2 (target+14)⟩
    · simp only [even,ite_false]
      change [BusAccess.highByte (fullImageFreshTripleWord machine ((BitVec.ofNat 16 (target+14) : Word)+1))]=[0xe9] ∧
        (BitVec.ofNat 16 (target+14) : Word)+1+2=BitVec.ofNat 16 (target+17)
      rw [add1,high]
      exact ⟨rfl,add2 (target+15)⟩
  · have odd := oddQueued rfl
    have even : ¬(target+14)%2=0 := by omega
    simp only [fullImageShortBranchConsumed,ite_true,even,ite_false]
    change [BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+15)))]=[0xe9] ∧
      (BitVec.ofNat 16 (target+15) : Word)+2=BitVec.ofNat 16 (target+17)
    rw [high]
    exact ⟨rfl,add2 (target+15)⟩

theorem fullCompile_print_sign_branch_bios_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (found : lookupLabel image.labels 10=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+14))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x78] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if queued then 1 else 0)))
    (oddQueued : queued=true → (target+14)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else 16)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.sign then [] else if (target+14)%2=0 then [] else [0xe9]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else if (target+14)%2=0 then 16 else 17)) := by
  obtain ⟨bound,bytes⟩ := fullCompile_print_sign_branch_loaded compiled pre.nativeCode pre.codeSegment found
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,readyFinal⟩ :=
    fullImage_short_branch_execution 3 .sign queued profiles haltProfile waitProfile pre data bytes fixed (by omega) entry
      queue next oddQueued platform ready
  have cpu := fullImage_native_cpu_step_restrict
    (fullImage_short_branch_returned_cpu 3 .sign queued profiles (target+14) before bytes entry) core
  have ip : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else 16)) := by
    rw [arch]
    exact fullImage_print_sign_branch_ip entry
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags := by
    rw [arch,← fullImage_short_branch_arch 3 .sign before.bus.machine.arch]
    exact ⟨rfl,rfl,rfl,rfl⟩
  have consumed := fullCompile_print_sign_consumed_queue queued compiled pre.nativeCode pre.codeSegment found oddQueued
  have emittedArch := arch.trans (fullImage_short_branch_arch 3 .sign before.bus.machine.arch).symm
  have queues : final.bus.machine.prefetch.bytes=(if before.bus.machine.arch.flags.sign then [] else if (target+14)%2=0 then [] else [0xe9]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if before.bus.machine.arch.flags.sign then 19 else if (target+14)%2=0 then 16 else 17)) := by
    rw [prefetch]
    cases sf : before.bus.machine.arch.flags.sign
    · simpa only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,sf,Bool.false_eq_true,ite_false] using consumed
    · simp only [FullImageShortBranchKind.taken,FullImageShortBranchKind.condition,ControlFlow.conditionHolds,sf,ite_true]
      rw [emittedArch] at ip
      simp only [sf,ite_true] at ip
      exact ⟨True.intro,ip⟩
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),ip,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2,
    common,loaded,words,readyFinal,queues.1,queues.2⟩

end SlispCompiler.Correctness
