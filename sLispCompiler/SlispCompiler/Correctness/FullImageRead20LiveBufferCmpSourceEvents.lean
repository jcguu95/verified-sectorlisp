/- Read20 generalization for the original finite keyboard domain.
   Reuses the exact instruction proofs while removing only unused initial-data
   transport; actual resource, RAM, segment, caller and queue conclusions remain.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead20BufferGuardProvenance
import SlispCompiler.Correctness.FullImageRead20BufferCmpRuntime
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual native label20+12 CMP DI,DS:FFFE reads the live buffer word and
constructs a full RAM/epoch/retirement step at the SAME source/keyboard state.
The explicit live DI<=buffer premise implies actual JA=false.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_live_buffer_cmp_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (safe : (before.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false fullImageRead20BufferCmpInstruction 4 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+16) ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x77]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16+(if (target+12)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,actualFound,errorFound,base,whole⟩ := fullCompile_read20_buffer_guard_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+12-image.layout.codeStart=target-image.layout.codeStart+12 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+12)
      ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relativeBytes,wordBytes,relative] using whole) pre.nativeCode
  have bound : target+24≤65536 := by
    have length := congrArg List.length whole;simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have loaded : ∀ i byte, ([0x3b,0x3e,0xfe,0xff,0x77,3].map (BitVec.ofNat 8))[i]?=some byte →
      before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (target+12+i)))=byte := by
    intro i byte selected
    have inside : i<6 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
    have member : (([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)).map (BitVec.ofNat 8))[i]?=some byte := by
      rw [show [0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error (target+24)=
        [0x3b,0x3e,0xfe,0xff,0x77,3] ++ ([0xe9,3,0,0xe9] ++ relativeBytes error (target+24)) by rfl,
        List.map_append,List.getElem?_append]
      simpa [inside] using selected
    rw [pre.codeSegment];exact literal i byte member
  let final := fullImageRead20BufferCmpReturned profiles (BitVec.ofNat 16 (target+12)) before
  have run := fullImage_read20_buffer_cmp_event_step profiles haltProfile waitProfile fixed (by omega) loaded quiet.queue
    (by simpa only [entry] using quiet.cursor) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  obtain ⟨arch,prefetch,regs,segments,memory,ip,worldFrame,inputs⟩ := fullImage_read20_buffer_cmp_returned_frame profiles (BitVec.ofNat 16 (target+12)) before
  have actualArch := arch.trans (fullImage_read20_buffer_cmp_arch before.bus.machine.arch)
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 4=[0x3b,0x3e,0xfe,0xff] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 4=[0,1,2,3] by decide]
    simp only [List.map_cons,List.map_nil];rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 (target+12) : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (target+12+i) := BitVec.ofNat_add_ofNat (target+12) i
    rw [address 0,address 1,address 2,address 3,loaded 0 0x3b (by decide),loaded 1 0x3e (by decide),loaded 2 0xfe (by decide),loaded 3 0xff (by decide)];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode ([0x3b,0x3e,0xfe,0xff]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 4)=
      some (fullImageRead20BufferCmpInstruction,4) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [actualArch];exact ⟨false,by simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩
  have core := SectorLisp.X86.ArchitectureCore.base_step_lift cpu
  have common := pre.scratch_readonly compiled memory segments
    (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [arch];rfl)
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+16) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 4
  have noAbove : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .above=false := by
    rw [actualArch]
    have carry : (SectorLisp.X86.RuntimeCore.execute false fullImageRead20BufferCmpInstruction 4 before.bus.machine.arch).flags.carry=
      decide ((before.bus.machine.arch.regs .di).toNat<(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat) := rfl
    have zero : (SectorLisp.X86.RuntimeCore.execute false fullImageRead20BufferCmpInstruction 4 before.bus.machine.arch).flags.zero=
      (before.bus.machine.arch.regs .di-SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe==0) := rfl
    by_cases lower : (before.bus.machine.arch.regs .di).toNat<(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat
    · simp only [SectorLisp.X86.conditionHolds,carry,lower,decide_true,Bool.true_or,Bool.not_true]
    · have eq : before.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := BitVec.eq_of_toNat_eq (by omega)
      simp [SectorLisp.X86.conditionHolds,zero,eq]
  have successor := loaded 4 0x77 (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+15)))=0x77 :=
    (fullImageCode_word_bytes before.bus.machine (target+15) fixed (by omega)).2.trans
      (by simpa [Nat.add_assoc] using successor)
  have aligned : fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 (target+12))=decide ((target+12)%2=0) :=
    fullImageCode_alignment before.bus.machine (target+12) fixed (by omega)
  have queue : final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x77]) := by
    rw [prefetch];unfold fullImageGcGuardConsumed;rw [aligned]
    by_cases even : (target+12)%2=0
    · simp [even,fullImageFreshFourEvenConsumed]
    · simp only [even,decide_false,Bool.false_eq_true,↓reduceIte,fullImageFreshFourOddConsumed]
      simpa [BitVec.ofNat_add_ofNat,BitVec.add_assoc,Nat.add_assoc] using congrArg (fun b : Byte => [b]) high
  have cursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+16+(if (target+12)%2=0 then 0 else 1)) := by
    rw [prefetch];unfold fullImageGcGuardConsumed;rw [aligned]
    by_cases even : (target+12)%2=0
    · simp only [even,decide_true,↓reduceIte,fullImageFreshFourEvenConsumed,Nat.add_zero];rw [BitVec.add_assoc];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 4
    · simp only [even,decide_false,Bool.false_eq_true,↓reduceIte,fullImageFreshFourOddConsumed];rw [BitVec.add_assoc,BitVec.add_assoc];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 5
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),actualArch,finalIp,regs,noAbove,common,memory,segments,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],queue,cursor,
    fullImage_read20_buffer_cmp_returned_ready profiles (BitVec.ofNat 16 (target+12)) before quiet.toNativeReady,
    stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_live_buffer_cmp_source_events
