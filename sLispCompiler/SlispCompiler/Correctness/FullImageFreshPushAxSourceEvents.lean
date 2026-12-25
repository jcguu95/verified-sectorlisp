import SlispCompiler.Correctness.FullImageFreshPushAxEvents
import SlispCompiler.Correctness.FullImageRegisterPushExecutionResources
import SlispCompiler.Correctness.FullImageNativeSourceLiveMovePopBiosEvents
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Real fresh PUSH AX with genuine bus writes, source resources and the
   naturally retained next opcode. Aided by Muse Spark and Codex. -/
theorem fullImage_fresh_push_ax_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve site : Nat}
    {nextByte : Byte} {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 2+childReserve≤reserve) (bound : site+2≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x50)
    (nextOpcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=nextByte)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (final : InputControl.State Memory) (event : RunControl.Event),
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute (.push (.reg .ax)) 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (site+1) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .ax ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [nextByte] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+1+(if site%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageFreshPushAxReturned profiles before
  have ready := quiet.toNativeReady
  have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x50 := by
    simpa only [fullImageRetCodeAddress,quiet.cursor] using opcode
  have run := fullImage_fresh_push_ax_event_step profiles haltProfile waitProfile quiet.queue actual ready.owner platform ready.world
    ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
  have core := fullImage_fresh_push_ax_returned_core profiles before quiet.cursor actual
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=80::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=80::_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
      some (.base (.base (.base (.core (.push (.reg .ax))))),1) := by rw [fetched];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := fullImageCons_base_cpu decoded
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] := .cpu cpu (.zero _ world)
  obtain ⟨bytes,cursor,sp,ax,segments,memory,flags,ip⟩ := fullImage_fresh_push_ax_returned_frame profiles before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_push_ax_returned_control profiles before
  have finalReady : FullImageNativeEventReady before final :=
    ⟨by rfl,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,
      phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,
      ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
      fullImage_fresh_push_ax_returned_noGrant profiles before ready.unlocked ready.noGrant,
      fullImage_fresh_push_ax_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  have arch : final.bus.machine.arch=SectorLisp.X86.execute (.push (.reg .ax)) 1 before.bus.machine.arch := rfl
  have common : FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve := by
    rw [arch];exact fullImage_register_push_execution_resources .ax (by decide) compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
    rw [arch]
    have offset := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 lower
    have stored := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2) (value:=before.bus.machine.arch.regs .ax) ss
      (by change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat+1<65536;rw [offset];have := pre.room.upper;omega)
    exact stored.memory_frame (by rfl)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have queue := fullImage_native_fresh_single_queue before.bus.machine site nextByte fixed bound (quiet.cursor.trans entry) nextOpcode
  have registers : ∀ reg : SectorLisp.X86.Reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    intro reg distinct;rw [arch]
    change (if reg=.sp then before.bus.machine.arch.regs .sp-2 else before.bus.machine.arch.regs reg)=_
    rw [ite_eq_right distinct]
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_register_push_caller_word .ax (by decide) ss lower pre.room.upper above bounded
  exact ⟨final,_,run,core,bios,arch,ip.trans (by rw [entry];exact BitVec.ofNat_add_ofNat site 1),sp,registers,segments,flags,
    by rw [arch];exact fullImage_register_push_saved .ax (by decide) before.bus.machine.arch,
    common,finalKeyboard,words,bytes.trans queue.1,cursor.trans queue.2,finalReady⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_fresh_push_ax_source_events
