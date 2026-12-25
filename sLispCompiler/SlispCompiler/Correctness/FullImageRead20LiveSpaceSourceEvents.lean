/- Read20 generalization for the original finite keyboard domain.
   Reuses the exact instruction proofs while removing only unused initial-data
   transport; actual resource, RAM, segment, caller and queue conclusions remain.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead9InitializationProvenance
import SlispCompiler.Correctness.FullImageRead20SpaceCmpRuntime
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
/- Actual relocated label20+2 CMP AL,32 preserves resources, RAM/caller/keys
and exposes the exact real prefetch at the JBE entry, without a queue oracle.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_live_space_source_events
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+2))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x3c] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if queued then 1 else 0)))
    (oddQueued : queued=true → (target+2)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (fullImageRead20SpaceCmpInstruction 32) 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=decide ((SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤32) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch=(fullImageRead20SpaceCmpConsumed queued before.bus.machine (target+2)).prefetch ∧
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
  have bytes : FullImageRead20SpaceCmpBytes 32 before.bus.machine (target+2) := by
    constructor
    · rw [pre.codeSegment];exact literal 2 0x3c (by decide)
    · rw [pre.codeSegment];simpa [Nat.add_assoc] using literal 3 0x20 (by decide)
  let final := fullImageRead20SpaceCmpReturned queued profiles (target+2) 32 before
  have run := fullImage_read20_space_cmp_event_step (immediate:=32) queued profiles haltProfile waitProfile bytes fixed (by omega)
    queue cursor oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_read20_space_cmp_returned_core queued profiles (target+2) 32 before bytes entry
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x3c,32] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 (target+2) : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (target+2+i) := BitVec.ofNat_add_ofNat (target+2) i
    rw [address 0,address 1]
    simp only [Nat.add_zero]
    rw [bytes.1,bytes.2];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode ([0x3c,32]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (fullImageRead20SpaceCmpInstruction 32,2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpu := SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core
  obtain ⟨arch,prefetch,regs,segments,memory,ip,worldFrame,inputs⟩ :=
    fullImage_read20_space_cmp_returned_frame profiles queued (target+2) 32 before
  have actualArch : final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (fullImageRead20SpaceCmpInstruction 32) 2 before.bus.machine.arch :=
    arch.trans (fullImage_read20_space_cmp_arch _ _)
  have common := pre.scratch_readonly compiled memory segments
    (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [arch];rfl)
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  have below : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=decide ((SectorLisp.X86.readByteReg before.bus.machine.arch .al).toNat≤32) := by
    rw [actualArch]
    exact SectorLisp.X86.token_byte_cmp_below _ _ _
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),actualArch,finalIp,regs,below,common,memory,segments,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],prefetch,
    fullImage_read20_space_cmp_returned_ready queued profiles (target+2) 32 before ready,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_live_space_source_events
