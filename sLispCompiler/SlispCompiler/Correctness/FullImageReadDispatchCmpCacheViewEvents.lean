import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullRuntimeReadDispatchWindow
import SlispCompiler.Correctness.FullImageCmpBranchCacheViewEvents
import SlispCompiler.Correctness.FullImageCmpAlBiosEvents
import SectorLisp.X86.GetObjectDispatch
import SectorLisp.X86.TokenByteDecision
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual full-image raw185 CMP AL40, derived from the loaded patched runtime.
Natural odd fetch retains74 for JE; original BP resources and NUL token remain.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read_dispatch_cmp_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=185)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.getObjectCompare before.bus.machine.arch ∧
      final.bus.machine.arch.ip=187 ∧
      (final.bus.machine.arch.flags.zero=true ↔ SectorLisp.X86.readByteReg before.bus.machine.arch .al=40) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=[0x74] ∧ final.bus.machine.prefetch.nextOffset=188 ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have loaded : RuntimePatchesLoaded image before.bus.machine.arch := pre.runtimeWrites
  have window := fullCompile_readDispatch_originalWindow compiled loaded
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte0 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 185)=0x3c := by
    rw [cs]
    exact (window 0 (by decide)).trans (by decide)
  have byte1 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 186)=0x28 := by
    rw [cs]
    exact (window 1 (by decide)).trans (by decide)
  have byte2 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 187)=0x74 := by
    rw [cs]
    exact (window 2 (by decide)).trans (by decide)
  have bytes : FullImageCmpAlBytes 40 before.bus.machine 185 := ⟨byte0,byte1⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,resources,prefetch,words,ready⟩ :=
    fullImage_cmp_al_cache_view_events false profiles haltProfile waitProfile pre bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have canonical : final.bus.machine.arch=SectorLisp.X86.getObjectCompare before.bus.machine.arch := arch
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [canonical];exact ⟨rfl,rfl,rfl⟩
  have fetched4 := fullCompile_readDispatch_fetch_prefix compiled loaded cs entry
  have fetched2 : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x3c,0x28] := by
    have shorter := congrArg (List.take 2) fetched4
    simpa [List.take_take] using shorter
  have decoded : SectorLisp.X86.ArchitectureCore.decode
      ([0x3c,0x28]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (fullImageCmpAlInstruction 40),2) := by rfl
  rw [←fetched2,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [canonical]
    refine ⟨false,?_⟩
    simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]
    rfl
  have ip : final.bus.machine.arch.ip=187 := by rw [canonical];change before.bus.machine.arch.ip+2=187;rw [entry];rfl
  have zero : final.bus.machine.arch.flags.zero=true ↔ SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 := by
    rw [canonical]
    exact SectorLisp.X86.token_byte_cmp_zero _ _ _
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 186)=0x74 :=
    ((fullImageCode_word_bytes before.bus.machine 186 fixed (by decide)).2.trans byte2)
  have queue : final.bus.machine.prefetch.bytes=[0x74] := by
    rw [prefetch]
    change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 186)]=[0x74]
    rw [high]
  have cursor : final.bus.machine.prefetch.nextOffset=188 := by rw [prefetch];rfl
  have finalToken : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [frame.2.1,frame.2.2];exact tokenRep.bytes i inside
    · rw [frame.2.1,frame.2.2];exact tokenRep.terminator
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),canonical,ip,zero,
    frame.1,frame.2.1,frame.2.2,resources,finalToken,words,queue,cursor,ready,keyboard.memory_frame frame.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_dispatch_cmp_cache_view_events
