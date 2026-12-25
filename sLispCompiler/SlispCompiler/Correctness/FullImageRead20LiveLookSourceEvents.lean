/- Read20 generalization for the original finite keyboard domain.
   Reuses the exact instruction proofs while removing only unused initial-data
   transport; actual resource, RAM, segment, caller and queue conclusions remain.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead9InitializationProvenance
import SlispCompiler.Correctness.FullImageRead20LookMovRuntime
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SectorLisp.X86.GetTokenLoopDispatch
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual relocated label20 MOV AL,DL consumes the real empty or queued88
prefix and retains the next compiler-derived3C byte. Full source resources,
caller words and keyboard stay at the SAME actual endpoint.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_live_look_source_events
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
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.getTokenLoopLook before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+2) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x3c]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨native,nativeFound,base,moveWindow,lookFound,lookWindow⟩ := fullCompile_read9_initialization_bytes compiled
  have same : native+14=target := by rw [found] at lookFound;exact (Except.ok.inj lookFound).symm
  have relative : native-image.layout.codeStart+14=target-image.layout.codeStart := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target [0x88,0xd0,0x3c,0x20] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using lookWindow) pre.nativeCode
  have bound : target+4≤65536 := by
    have length := congrArg List.length lookWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bytes : FullImageRead20LookMovBytes before.bus.machine target := by
    constructor
    · rw [pre.codeSegment];exact literal 0 0x88 (by decide)
    · rw [pre.codeSegment];exact literal 1 0xd0 (by decide)
  let final := fullImageRead20LookMovReturned queued profiles target before
  have run := fullImage_read20_look_mov_event_step queued profiles haltProfile waitProfile bytes fixed (by omega)
    queue cursor oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_read20_look_mov_returned_core queued profiles target before bytes entry
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x88,0xd0] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (target+i) := BitVec.ofNat_add_ofNat target i
    rw [address 0,address 1]
    simp only [Nat.add_zero]
    rw [bytes.1,bytes.2];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode ([0x88,0xd0]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.moveByte (.reg .al) (.location (.reg .dl)),2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpu := SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core
  obtain ⟨arch,prefetch,regs,segments,memory,ip,worldFrame,inputs⟩ :=
    fullImage_read20_look_mov_returned_frame profiles queued target before
  have actualArch : final.bus.machine.arch=SectorLisp.X86.getTokenLoopLook before.bus.machine.arch := by rw [arch];rfl
  have registers (reg : Reg) (apart : reg≠.ax) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [regs];exact SectorLisp.X86.writeByteReg_other_word before.bus.machine.arch .al _ reg apart
  have common := pre.scratch_readonly compiled memory segments
    (registers .cx (by decide)) (registers .bp (by decide)) (registers .sp (by decide))
    (registers .bx (by decide)) (by rw [arch];rfl)
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+2) := by rw [ip,entry];exact BitVec.ofNat_add_ofNat target 2
  have successor : before.bus.machine.arch.memory
      (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (target+2)))=0x3c := by
    rw [pre.codeSegment];exact literal 2 0x3c (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine (BitVec.ofNat 16 (target+1)))=0x3c :=
    (fullImageCode_word_bytes before.bus.machine (target+1) fixed (by omega)).2.trans
      (by simpa only [Nat.add_assoc] using successor)
  have cursor1 : (BitVec.ofNat 16 target : Word)+1=BitVec.ofNat 16 (target+1) := BitVec.ofNat_add_ofNat target 1
  have finalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x3c]) := by
    rw [prefetch]
    cases queued
    · simp only [fullImageRead20LookMovConsumed,Bool.false_eq_true,↓reduceIte]
      by_cases even : target%2=0
      · simp only [even,↓reduceIte,fullImageFreshTwoConsumed]
      · simp only [even,↓reduceIte,fullImageFreshOddPairConsumed,fullImageGcPairConsumed];rw [cursor1,high]
    · have odd := oddQueued rfl
      simp only [fullImageRead20LookMovConsumed,↓reduceIte,fullImageGcPairConsumed,show ¬target%2=0 by omega,high]
  have finalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if target%2=0 then 0 else 1)) := by
    rw [prefetch]
    cases queued
    · simp only [fullImageRead20LookMovConsumed,Bool.false_eq_true,↓reduceIte]
      by_cases even : target%2=0
      · simp only [even,↓reduceIte,fullImageFreshTwoConsumed,Nat.add_zero];exact BitVec.ofNat_add_ofNat target 2
      · simp only [even,↓reduceIte,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
        rw [BitVec.add_assoc];exact BitVec.ofNat_add_ofNat target 3
    · have odd := oddQueued rfl
      simp only [fullImageRead20LookMovConsumed,↓reduceIte,fullImageGcPairConsumed,show ¬target%2=0 by omega]
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+1) 2
  have character : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    rw [arch];exact SectorLisp.X86.readByteReg_write_same before.bus.machine.arch .al _
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one]
    rw [registers .dx (by decide)]
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),actualArch,finalIp,character,registers,pending,common,memory,segments,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],finalQueue,finalCursor,
    fullImage_read20_look_mov_returned_ready queued profiles target before ready,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_live_look_source_events
