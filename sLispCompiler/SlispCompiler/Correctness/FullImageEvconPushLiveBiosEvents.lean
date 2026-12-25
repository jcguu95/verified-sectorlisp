import SlispCompiler.Correctness.FullImageStackBoundaryLive
import SlispCompiler.Correctness.FullImageEvconPushBiosEvents
import SlispCompiler.Correctness.FullImageEvconCallLiveResources

/- Actual predicate CALL ingress with current heap and live resources.
Original proofs and loader snapshot preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_push_live_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=390)
    (covered : 2+childReserve≤reserve)
    (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=fullImageFreshPushDiArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=391 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .di ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      (FullImageStackBoundary before.bus.machine.arch → FullImageStackBoundary final.bus.machine.arch) ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x8b 391 392 := by
  let final := fullImageFreshPushDiReturned profiles before
  have arch : final.bus.machine.arch=fullImageFreshPushDiArch before.bus.machine.arch := rfl
  have window := fullCompile_evconPrelude_originalWindow compiled pre.runtimeWrites
  have next : before.bus.machine.prefetch.nextOffset=390 := quiet.cursor.trans entry
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x57 := by
    unfold fullImageRetCodeAddress;rw [next,pre.codeSegment];exact window 0 (by decide)
  have run := fullImage_fresh_push_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world
    quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_fresh_push_di_returned_core profiles before quiet.cursor opcode
  have original : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x57 := by
    unfold fullImageRetCodeAddress at opcode;rw [quiet.cursor] at opcode;exact opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=87::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,original];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.push (.reg .di))))),1) := by rw [fetched];rfl
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch];exact fullImage_fresh_push_di_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have upper := pre.room.upper
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,by rw [offset];omega⟩
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_fresh_push_di_caller_word ss lower upper above bounded
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    change (BusAccess.Target.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.prefetch.nextOffset)).aligned=true
    rw [next,fixed];decide
  have byte1 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 391)=0x8b := by
    rw [pre.codeSegment];exact window 1 (by decide)
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x8b := by
    unfold fullImageRetCodeWord fullImageRetCodeAddress;rw [next]
    exact (fullImageCode_word_bytes before.bus.machine 390 fixed (by decide)).2.trans byte1
  have queue : final.bus.machine.prefetch.bytes=[0x8b] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[0x8b]
    simp [fullImageRetFreshConsumed,aligned,high]
  have cursor : final.bus.machine.prefetch.nextOffset=392 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=392
    simp [fullImageRetFreshConsumed,aligned,next]
  have ip : final.bus.machine.arch.ip=391 := by rw [arch];change before.bus.machine.arch.ip+1=391;rw [entry];rfl
  have finalQuiet : FullImagePairlisQueuedQuiet before final 0x8b 391 392 :=
    ⟨rfl,rfl,queue,cursor,ip,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_fresh_push_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_fresh_push_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have boundaryFrame : FullImageStackBoundary before.bus.machine.arch → FullImageStackBoundary final.bus.machine.arch := by
    intro boundary;rw [arch];exact boundary.fresh_push_di compiled pre lower
  refine ⟨final,_,run,core,bios,arch,ip,rfl,?_,?_,common,boundaryFrame,callers,finalQuiet⟩
  · intro reg distinct;rw [arch];simp [fullImageFreshPushDiArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,SectorLisp.X86.readOperand,distinct]
  · rw [arch];exact fullImage_fresh_push_di_saved _

end SlispCompiler.Correctness
