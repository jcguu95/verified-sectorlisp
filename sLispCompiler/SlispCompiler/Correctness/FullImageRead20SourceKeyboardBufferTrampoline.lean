import SlispCompiler.Correctness.FullImageRead20BufferGuardProvenance
import SlispCompiler.Correctness.FullImageRead20BufferJaRuntime
import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual native label20+16 JA/E9 paths preserve SAME current resources,
caller RAM and keyboard. Taken JA flushes, untaken odd JA retains realE9.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_source_keyboard_buffer_trampoline
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {origin limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok origin) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 ((origin+12)+4))
    (queue : before.bus.machine.prefetch.bytes=if (origin+12)%2=0 then [] else [0x77])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((origin+12)+4+(if (origin+12)%2=0 then 0 else 1)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ error final events,
      lookupLabel image.labels 2=.ok error ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above then BitVec.ofNat 16 error else BitVec.ofNat 16 ((origin+12)+12)) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,actualFound,errorFound,base,whole⟩ := fullCompile_read20_buffer_guard_bytes compiled
  have same : actual=origin := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have bound : origin+24≤65536 := by
    have length := congrArg List.length whole;simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have relative : origin+12-image.layout.codeStart=origin-image.layout.codeStart+12 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (origin+12)
      ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error ((origin+12)+12)) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relativeBytes,wordBytes,relative,Nat.add_assoc] using whole) pre.nativeCode
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bytes : FullImageRead20BufferJaBytes before.bus.machine ((origin+12)+4) := by
    constructor
    · rw [pre.codeSegment];exact literal 4 0x77 (by simp [relativeBytes,wordBytes])
    · rw [pre.codeSegment];simpa [Nat.add_assoc] using literal 5 3 (by simp [relativeBytes,wordBytes])
  let queued := decide ((origin+12)%2≠0)
  have inputQueue : before.bus.machine.prefetch.bytes=if queued then [0x77] else [] := by
    rw [queue];by_cases even : (origin+12)%2=0 <;> simp [queued,even]
  have inputCursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((origin+12)+4+(if queued then 1 else 0)) := by
    rw [cursor];by_cases even : (origin+12)%2=0 <;> simp [queued,even]
  have odd : queued=true → ((origin+12)+4)%2=1 := by intro h;have ne : (origin+12)%2≠0 := of_decide_eq_true h;omega
  let middle := fullImageRead20BufferJaReturned queued profiles ((origin+12)+4) before
  have branchRun := fullImage_read20_buffer_ja_event_step queued profiles haltProfile waitProfile bytes fixed (by omega)
    inputQueue inputCursor odd ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision
  have branchCore := fullImage_read20_buffer_ja_returned_core queued profiles ((origin+12)+4) before bytes entry
  have decoded : SectorLisp.X86.RuntimeCore.decode ([0x77,3]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (.base (.core (.branch .above 3))),2) := rfl
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x77,3] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 ((origin+12)+4) : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 ((origin+12)+4+i) := BitVec.ofNat_add_ofNat ((origin+12)+4) i
    rw [address 0,address 1];simp only [Nat.add_zero,bytes.1,bytes.2];rfl
  rw [←fetched,List.take_append_drop] at decoded
  have branchCpu := SectorLisp.X86.ArchitectureCore.base_step_restrict decoded branchCore
  obtain ⟨regs,segments,memory,flags,worldFrame,inputs⟩ := fullImage_read20_buffer_ja_returned_frame queued profiles ((origin+12)+4) before
  have arch := fullImage_read20_buffer_ja_returned_arch queued profiles ((origin+12)+4) before
  have common := pre.scratch_readonly compiled memory segments
    (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [regs]) (congrArg (fun f => f.direction) flags)
  have middleData : DataBytesLoaded image middle.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have middleReady := fullImage_read20_buffer_ja_returned_ready queued profiles ((origin+12)+4) before ready
  let taken := SectorLisp.X86.conditionHolds before.bus.machine.arch.flags .above
  have condition : ControlFlow.conditionHolds before.bus.machine.arch.flags .a=taken := rfl
  have middleIp : middle.bus.machine.arch.ip=BitVec.ofNat 16 ((origin+12)+(if taken then 9 else 6)) := by
    rw [arch]
    change (ControlFlow.conditionalData before.bus.machine.arch .a 3 2).ip=_
    cases h : taken
    all_goals simp [ControlFlow.conditionalData,ControlFlow.branchTaken,condition,h,ControlFlow.nextIP,
      ControlFlow.signedDisplacement,SectorLisp.X86.setIp,entry,BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have successor : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((origin+12)+6)))=0xe9 := by
    rw [pre.codeSegment];exact literal 6 0xe9 (by simp [relativeBytes,wordBytes])
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 ((origin+12)+5)))=0xe9 :=
    (fullImageCode_word_bytes before.bus.machine ((origin+12)+5) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc] using successor)
  obtain ⟨returnedQueue,returnedCursor⟩ := fullImage_read20_buffer_ja_returned_prefetch queued profiles ((origin+12)+4) before
  have middleQueue : middle.bus.machine.prefetch.bytes=(if taken then [] else if (origin+12)%2=0 then [] else [0xe9]) := by
    rw [returnedQueue,condition]
    cases h : taken
    · simp only [Bool.false_eq_true,↓reduceIte]
      by_cases even : (origin+12)%2=0
      · simp [queued,even,fullImageRead20BufferJaConsumed,show ((origin+12)+4)%2=0 by omega,fullImageFreshTwoConsumed]
      · simp only [queued,even,ne_eq,not_false_eq_true,decide_true,fullImageRead20BufferJaConsumed,↓reduceIte,fullImageGcPairConsumed]
        simpa [Nat.add_assoc] using congrArg (fun b : Byte => [b]) high
    · rfl
  have middleCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((origin+12)+(if taken then 9 else if (origin+12)%2=0 then 6 else 7)) := by
    rw [returnedCursor,condition]
    cases h : taken
    · simp only [Bool.false_eq_true,↓reduceIte]
      by_cases even : (origin+12)%2=0
      · simp only [queued,even,ne_eq,not_true_eq_false,decide_false,fullImageRead20BufferJaConsumed,Bool.false_eq_true,↓reduceIte,
          show ((origin+12)+4)%2=0 by omega,fullImageFreshTwoConsumed]
        simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat ((origin+12)+4) 2
      · simp only [queued,even,ne_eq,not_false_eq_true,decide_true,fullImageRead20BufferJaConsumed,↓reduceIte,fullImageGcPairConsumed]
        simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat ((origin+12)+5) 2
    · have ip := middleIp
      rw [arch] at ip
      simpa only [h,↓reduceIte] using ip
  let jumpSite := (origin+12)+(if taken then 9 else 6)
  let jumpTarget := if taken then error else (origin+12)+12
  let jumpQueued := if taken then false else decide ((origin+12)%2≠0)
  have jumpLoaded : NativeGcRelativeJumpLoaded image middle.bus.machine.arch jumpSite jumpTarget := by
    have middleWindow : NativeSourceLiteralLoaded image middle.bus.machine.arch (origin+12)
        ([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error ((origin+12)+12)) :=
      NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relativeBytes,wordBytes,relative,Nat.add_assoc] using whole) common.nativeCode
    cases h : taken
    · intro i byte selected
      dsimp [jumpSite,jumpTarget] at selected ⊢
      simp only [h] at selected ⊢
      have raw : ([0xe9] ++ relativeBytes ((origin+12)+12) ((origin+12)+6+3)).map (BitVec.ofNat 8)=[0xe9,3,0] := by
        have distance : (origin+12)+12+65536-((origin+12)+6+3)=65539 := by omega
        simp [relativeBytes,wordBytes,distance]
      change (([0xe9] ++ relativeBytes ((origin+12)+12) ((origin+12)+6+3)).map (BitVec.ofNat 8))[i]?=some byte at selected
      rw [raw] at selected
      have offset : i<3 := by have b := (List.getElem?_eq_some_iff.mp selected).1;simpa using b
      have options : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases options with rfl|rfl|rfl
      all_goals simp at selected;subst byte
      · simpa [Nat.add_assoc] using middleWindow 6 0xe9 (by simp [relativeBytes,wordBytes])
      · simpa [Nat.add_assoc] using middleWindow 7 3 (by simp [relativeBytes,wordBytes])
      · simpa [Nat.add_assoc] using middleWindow 8 0 (by simp [relativeBytes,wordBytes])
    · intro i byte selected
      dsimp [jumpSite,jumpTarget] at selected ⊢
      simp only [h] at selected ⊢
      change (([0xe9] ++ relativeBytes error ((origin+12)+9+3)).map (BitVec.ofNat 8))[i]?=some byte at selected
      have offset : i<3 := by have b := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using b
      have appended : (([0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error ((origin+12)+12)).map (BitVec.ofNat 8))[9+i]?=some byte := by
        rw [show [0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0,0xe9] ++ relativeBytes error ((origin+12)+12)=
          [0x3b,0x3e,0xfe,0xff,0x77,3,0xe9,3,0] ++ ([0xe9] ++ relativeBytes error ((origin+12)+12)) by rfl,
          List.map_append,List.getElem?_append]
        simp only [List.length_map,List.length_cons,List.length_nil,show ¬9+i<9 by omega,↓reduceIte,show 9+i-9=i by omega]
        simpa [Nat.add_assoc] using selected
      simpa [jumpSite,h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using middleWindow (9+i) byte appended
  have jumpQueue : middle.bus.machine.prefetch.bytes=if jumpQueued then [0xe9] else [] := by
    rw [middleQueue];cases h : taken <;> by_cases even : (origin+12)%2=0 <;> simp [jumpQueued,h,even]
  have jumpCursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (jumpSite+(if jumpQueued then 1 else 0)) := by
    rw [middleCursor];cases h : taken <;> by_cases even : (origin+12)%2=0 <;> simp [jumpSite,jumpQueued,h,even,Nat.add_assoc]
  have jumpOdd : jumpQueued=true → jumpSite%2=1 := by
    cases h : taken
    · simp only [jumpQueued,h,Bool.false_eq_true,↓reduceIte]
      intro q;have ne : (origin+12)%2≠0 := of_decide_eq_true q
      simp only [jumpSite,h,Bool.false_eq_true,↓reduceIte];omega
    · simp only [jumpQueued,h,↓reduceIte,Bool.false_eq_true];intro q;contradiction
  have jumpBound : jumpSite+3≤65536 := by
    cases h : taken <;> simp only [jumpSite,h,Bool.false_eq_true,↓reduceIte] <;> omega
  have middleFixed : middle.bus.machine.arch.segments .cs=0x2000 := (congrFun segments .cs).trans fixed
  obtain ⟨final,jumpEvents,jumpRun,jumpCpu,finalIp,finalQueue,finalCursor,frame⟩ :=
    fullImage_native_jump_cpu_event_execution jumpQueued profiles haltProfile waitProfile jumpLoaded common.codeSegment
      middleFixed jumpBound middleIp jumpQueue jumpCursor jumpOdd middleReady.owner platform middleReady.world middleReady.running
      middleReady.noReset middleReady.previousReset middleReady.boundary middleReady.idle middleReady.acknowledge middleReady.decision
      middleReady.unlocked middleReady.noGrant middleReady.noNmi middleReady.noIntr middleReady.noTrap
  have jumpCore := SectorLisp.X86.ArchitectureCore.base_steps_lift jumpCpu
  have finalMemory := frame.memory.trans memory
  have finalSegments := frame.segments.trans segments
  have finalRegs := frame.regs.trans regs
  have finalFlags := frame.flags.trans flags
  have finalPre := common.scratch_readonly compiled frame.memory frame.segments
    (by rw [frame.regs]) (by rw [frame.regs]) (by rw [frame.regs]) (by rw [frame.regs]) (congrArg (fun f => f.direction) frame.flags)
  have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [frame.memory];exact middleData i byte member
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs.trans middleReady.inputs,finalQueue,finalCursor,
      frame.owner.trans middleReady.owner,frame.running,(congrArg (fun x => x.reset) frame.inputs).trans middleReady.noReset,
      frame.reset.trans middleReady.previousReset,frame.phase.trans middleReady.boundary,frame.idle.trans middleReady.idle,
      frame.ack.trans middleReady.acknowledge,frame.unlocked,frame.nmi.trans middleReady.noNmi,
      (congrArg (fun x => x.intr) frame.inputs).trans middleReady.noIntr,(congrArg (fun f => f.trap) frame.flags).trans middleReady.noTrap,
      frame.grant,frame.decision⟩
  have resultIp : final.bus.machine.arch.ip=(if taken then BitVec.ofNat 16 error else BitVec.ofNat 16 ((origin+12)+12)) := by
    cases h : taken <;> simpa [jumpTarget,h] using finalIp
  exact ⟨error,final,_,errorFound,RunControl.steps_trans (.next branchRun (.refl _)) jumpRun,
    fullImageConsCpu_steps_trans (.succ branchCpu (.zero _)) jumpCpu,
    fullImageGcArchitectureCore_steps_trans (.succ branchCore (.zero _)) jumpCore,
    SectorLisp.X86.bios_execution_base_steps (fullImageConsCpu_steps_trans (.succ branchCpu (.zero _)) jumpCpu) world,
    resultIp,finalRegs,finalFlags,finalPre,finalData,finalMemory,finalSegments,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [finalMemory,finalSegments],quiet,
    stub.memory_frame finalMemory,keyboard.memory_frame finalMemory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_source_keyboard_buffer_trampoline
