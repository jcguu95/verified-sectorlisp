import SlispCompiler.Correctness.FullImageRead9InitializationProvenance
import SlispCompiler.Correctness.FullImageRead9InitMovRuntime
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SectorLisp.X86.GetTokenEntryPrelude
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual native9+12 MOV DI,CX initializes heap scratch at original label20.
The naturally retained next opcode88 is compiler-derived for odd alignment.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read9_source_keyboard_initialization
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 9=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      lookupLabel image.labels 20=.ok (target+14) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.getTokenEnter before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x88]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if (target+12)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,window,nextFound,lookWindow⟩ := fullCompile_read9_initialization_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have moveRelative : target+12-image.layout.codeStart=target-image.layout.codeStart+12 := by omega
  have lookRelative : target+14-image.layout.codeStart=target-image.layout.codeStart+14 := by omega
  have moveLoaded : NativeSourceLiteralLoaded image before.bus.machine.arch (target+12) [0x89,0xcf] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [moveRelative] using window) pre.nativeCode
  have lookLoaded : NativeSourceLiteralLoaded image before.bus.machine.arch (target+14) [0x88,0xd0,0x3c,0x20] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [lookRelative] using lookWindow) pre.nativeCode
  have bound : target+18≤65536 := by
    have length := congrArg List.length lookWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bytes : FullImageRead9InitMovBytes before.bus.machine (target+12) := by
    constructor
    · rw [pre.codeSegment];simpa only [Nat.add_zero] using moveLoaded 0 0x89 (by decide)
    · rw [pre.codeSegment];exact moveLoaded 1 0xcf (by decide)
  let final := fullImageRead9InitMovReturned false profiles (target+12) before
  have run := fullImage_read9_init_mov_event_step false profiles haltProfile waitProfile bytes fixed (by omega)
    quiet.queue (by simpa [entry] using quiet.cursor) (by simp) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_read9_init_mov_returned_core false profiles (target+12) before bytes entry
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x89,0xcf] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 (target+12) : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (target+12+i) := BitVec.ofNat_add_ofNat (target+12) i
    rw [address 0,address 1,bytes.1,bytes.2];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode ([0x89,0xcf]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (.base (.core (.mov (.reg .di) (.reg .cx)))),2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpu := SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core
  obtain ⟨arch,prefetch,regs,segments,memory,ip,worldFrame,inputs⟩ :=
    fullImage_read9_init_mov_returned_frame profiles false (target+12) before
  have actualArch : final.bus.machine.arch=SectorLisp.X86.getTokenEnter before.bus.machine.arch := by rw [arch];rfl
  have common := pre.scratch_readonly compiled memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl) (by rw [arch];rfl)
  have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next := by
    rw [regs];exact pre.representation.runtime.evaluation.heap.frontier
  have empty : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] := by
    have capacity := pre.representation.runtime.evaluation.heap.capacity
    refine ⟨by simp only [List.length_nil];omega,?_,?_⟩
    · intro byte member;cases member
    · intro i inside;simp at inside
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+14) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2
  have successor : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 ((target+12)+2)))=0x88 := by
    rw [pre.codeSegment];simpa [Nat.add_assoc] using lookLoaded 0 0x88 (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 ((target+12)+1)))=0x88 :=
    (fullImageCode_word_bytes before.bus.machine ((target+12)+1) fixed (by omega)).2.trans
      (by simpa [Nat.add_assoc] using successor)
  have queue : final.bus.machine.prefetch.bytes=(if (target+12)%2=0 then [] else [0x88]) := by
    rw [prefetch]
    by_cases even : (target+12)%2=0
    · simp only [fullImageRead9InitMovConsumed,Bool.false_eq_true,↓reduceIte,even,fullImageFreshTwoConsumed]
    · simp only [fullImageRead9InitMovConsumed,Bool.false_eq_true,↓reduceIte,even,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
      have cursor1 : (BitVec.ofNat 16 (target+12) : Word)+1=BitVec.ofNat 16 ((target+12)+1) := BitVec.ofNat_add_ofNat (target+12) 1
      rw [cursor1,high]
  have cursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if (target+12)%2=0 then 0 else 1)) := by
    rw [prefetch]
    by_cases even : (target+12)%2=0
    · simp only [fullImageRead9InitMovConsumed,Bool.false_eq_true,↓reduceIte,even,fullImageFreshTwoConsumed,Nat.add_zero]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2
    · simp only [fullImageRead9InitMovConsumed,Bool.false_eq_true,↓reduceIte,even,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
      rw [BitVec.add_assoc]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 3
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg];rw [regs];rfl
  exact ⟨final,_,nextFound,run,cpu,core,.cpu cpu (.zero _ world),actualArch,finalIp,di,empty,
    by rw [regs];rfl,pending,common,finalData,memory,segments,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],queue,cursor,
    fullImage_read9_init_mov_returned_ready false profiles (target+12) before quiet.toNativeReady,
    stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read9_source_keyboard_initialization
