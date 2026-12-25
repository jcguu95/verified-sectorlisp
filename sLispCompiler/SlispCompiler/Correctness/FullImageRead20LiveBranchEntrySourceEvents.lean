/- Read20 generalization for the original finite keyboard domain.
   Reuses the exact instruction proofs while removing only unused initial-data
   transport; actual resource, RAM, segment, caller and queue conclusions remain.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead20LiveLookSourceEvents
import SlispCompiler.Correctness.FullImageRead20LiveSpaceSourceEvents
import SlispCompiler.Correctness.FullImageRead20BranchProvenance
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Complete actual relocated MOV AL,DL/CMP AL,32 prefix at the SAME control
endpoint, with actual pending comparison and both natural fetch alignments.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_live_branch_entry_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x88] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+(if queued then 1 else 0)))
    (oddQueued : queued=true → target%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.getTokenLoopSpace before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=decide ((SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x76]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+4+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨middle,movEvent,movRun,movCpu,movCore,movBios,movArch,middleIp,al,movRegs,movPending,middlePre,
    movMemory,movSegments,movWords,movQueue,movCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_read20_live_look_source_events queued world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry queue cursor oddQueued platform ready
  let nextQueued := decide (target%2≠0)
  have nextQueue : middle.bus.machine.prefetch.bytes=if nextQueued then [0x3c] else [] := by
    rw [movQueue];by_cases even : target%2=0 <;> simp [nextQueued,even]
  have nextCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if nextQueued then 1 else 0)) := by
    rw [movCursor];by_cases even : target%2=0 <;> simp [nextQueued,even]
  have nextOdd : nextQueued=true → (target+2)%2=1 := by
    intro h;have odd : target%2≠0 := of_decide_eq_true h;omega
  obtain ⟨final,cmpEvent,cmpRun,cmpCpu,cmpCore,cmpBios,cmpArch,finalIp,cmpRegs,below,finalPre,
    cmpMemory,cmpSegments,cmpWords,prefetch,finalReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read20_live_space_source_events nextQueued world profiles haltProfile waitProfile compiled middlePre
      middleKeyboard middleStub found middleIp nextQueue nextCursor nextOdd platform {middleReady with inputs:=rfl}
  have actual : final.bus.machine.arch=SectorLisp.X86.getTokenLoopSpace before.bus.machine.arch := by
    rw [cmpArch,movArch];rfl
  have character : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg];rw [cmpRegs];exact al
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg];rw [cmpRegs];exact movPending
  have compared : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=decide ((SectorLisp.X86.readByteReg before.bus.machine.arch .dl).toNat≤32) := by
    rw [below,al]
  obtain ⟨chosen,next,actualFound,nextFound,base,_,whole⟩ := fullCompile_read20_branch_bytes compiled
  have same : chosen=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst chosen
  have literal : NativeSourceLiteralLoaded image middle.bus.machine.arch target
      ([0x88,0xd0,0x3c,0x20,0x76,3,0xe9,3,0,0xe9] ++ relativeBytes next (target+12)) :=
    NativeSourceLiteralLoaded.of_code base (by simpa [relativeBytes,wordBytes] using whole) middlePre.nativeCode
  have bound : target+12≤65536 := by
    have length := congrArg List.length whole
    simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : middle.bus.machine.arch.segments .cs=0x2000 := by
    rw [middlePre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have successor : middle.bus.machine.arch.memory
      (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (target+4)))=0x76 := by
    rw [middlePre.codeSegment];exact literal 4 0x76 (by simp [relativeBytes,wordBytes])
  have high : BusAccess.highByte (fullImageFreshTripleWord middle.bus.machine (BitVec.ofNat 16 (target+3)))=0x76 :=
    (fullImageCode_word_bytes middle.bus.machine (target+3) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc] using successor)
  have finalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x76]) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp only [nextQueued,even,ne_eq,not_true_eq_false,decide_false,fullImageRead20SpaceCmpConsumed,
        Bool.false_eq_true,↓reduceIte,show (target+2)%2=0 by omega,fullImageFreshTwoConsumed]
    · simp only [nextQueued,even,ne_eq,not_false_eq_true,decide_true,fullImageRead20SpaceCmpConsumed,
        ↓reduceIte,fullImageGcPairConsumed,high]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+4+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : target%2=0
    · simp only [nextQueued,even,ne_eq,not_true_eq_false,decide_false,fullImageRead20SpaceCmpConsumed,
        Bool.false_eq_true,↓reduceIte,show (target+2)%2=0 by omega,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
    · simp only [nextQueued,even,ne_eq,not_false_eq_true,decide_true,fullImageRead20SpaceCmpConsumed,
        ↓reduceIte,fullImageGcPairConsumed]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+3) 2
  exact ⟨final,_,RunControl.steps_trans (.next movRun (.refl _)) (.next cmpRun (.refl _)),
    .succ movCpu (.succ cmpCpu (.zero _)),.succ movCore (.succ cmpCore (.zero _)),
    SectorLisp.X86.bios_execution_append movBios cmpBios,actual,finalIp,character,
    fun reg apart => by rw [cmpRegs];exact movRegs reg apart,pending,compared,finalPre,
    cmpMemory.trans movMemory,cmpSegments.trans movSegments,fun offset => (cmpWords offset).trans (movWords offset),
    finalQueue,finalCursor,middleReady.trans finalReady,finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_live_branch_entry_source_events
