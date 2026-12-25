import SlispCompiler.Correctness.FullImageReadDispatchCmpCacheViewEvents
import SlispCompiler.Correctness.FullImageShortBranchBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual raw187 JE consumes the naturally retained74 opcode and RAM99 byte.
The actual taken or sampled non-taken prefetch is retained, with all resources.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read_dispatch_je_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=187)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=[0x74]) (cursor : before.bus.machine.prefetch.nextOffset=188)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.branch .equal 99) 2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 288 else 189) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch=(if before.bus.machine.arch.flags.zero then
        {bytes:=[],nextOffset:=288} else (fullImageShortBranchConsumed true before.bus.machine 187).prefetch) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have loaded : RuntimePatchesLoaded image before.bus.machine.arch := pre.runtimeWrites
  have window := fullCompile_readDispatch_originalWindow compiled loaded
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have byte2 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 187)=0x74 := by
    rw [cs];exact (window 2 (by decide)).trans (by decide)
  have byte3 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 188)=99 := by
    rw [cs];exact (window 3 (by decide)).trans (by decide)
  have bytes : FullImageShortBranchBytes 99 .equal before.bus.machine 187 := ⟨byte2,byte3⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,resources,prefetch,words,finalReady⟩ :=
    fullImage_short_branch_cache_view_events 99 .equal true profiles haltProfile waitProfile pre bytes fixed (by decide) entry
      queue cursor (by intro _;decide) platform ready
  have canonical : final.bus.machine.arch=SectorLisp.X86.execute (.branch .equal 99) 2 before.bus.machine.arch := arch
  have frame : final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags := by
    rw [canonical]
    cases flag : before.bus.machine.arch.flags.zero <;>
      simp [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,flag]
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 288 else 189) := by
    rw [canonical]
    cases flag : before.bus.machine.arch.flags.zero <;>
      simp [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,flag,entry]
  have tailWindow : RuntimeOriginalWindowLoaded image before.bus.machine.arch 187 2 := by
    intro i inside
    have value := window (i+2) (by omega)
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using value
  have fetched := fetch_runtimeOriginalWindow_prefix tailWindow cs entry (by decide) (by rw [SectorLisp.X86.Binary.size];decide)
  have literal : (List.range 2).map (fun i => SectorLisp.X86.binaryByte (187+i))=[0x74,99] := by decide
  rw [literal] at fetched
  have decoded : SectorLisp.X86.ArchitectureCore.decode
      ([0x74,99]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (FullImageShortBranchKind.equal.coreInstruction 99),2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch]
    refine ⟨false,?_⟩
    simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]
    rfl
  have taken : FullImageShortBranchKind.equal.taken before.bus.machine.arch=before.bus.machine.arch.flags.zero := rfl
  rw [taken] at prefetch
  have actualPrefetch : final.bus.machine.prefetch=(if before.bus.machine.arch.flags.zero then
      {bytes:=[],nextOffset:=288} else (fullImageShortBranchConsumed true before.bus.machine 187).prefetch) := by
    cases flag : before.bus.machine.arch.flags.zero
    · simpa [flag] using prefetch
    · have resetIp : (fullImageShortBranchArch 99 .equal before.bus.machine.arch).ip=288 := by
        rw [fullImage_short_branch_arch,←arch]
        simpa only [flag,↓reduceIte] using ip
      have forced := prefetch
      rw [flag] at forced
      simp only [↓reduceIte] at forced
      rw [resetIp] at forced
      simpa only [flag,↓reduceIte] using forced
  have finalToken : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [frame.2.1,frame.2.2.1];exact tokenRep.bytes i inside
    · rw [frame.2.1,frame.2.2.1];exact tokenRep.terminator
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),canonical,ip,
    frame.1,frame.2.1,frame.2.2.1,frame.2.2.2,resources,finalToken,words,actualPrefetch,finalReady,keyboard.memory_frame frame.2.1⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_dispatch_je_cache_view_events
