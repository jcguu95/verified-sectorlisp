import SlispCompiler.Correctness.FullImagePutCharRequestBiosEvents
import SlispCompiler.Correctness.FullImageMoveAhExecutionFrames
/- Genuine PutChar resources independent of the changing DX role.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_put_char_request_any_cache_view_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {cache : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (entry : before.bus.machine.arch.ip=149)
    (platform : environment.platform=OperandBus.ramPlatform)
    (queueIn : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursorIn : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
    (quiet : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.putCharRequestState before.bus.machine.arch ∧
      final.bus.machine.arch.ip=151 ∧ SectorLisp.X86.readByteReg final.bus.machine.arch .ah=14 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al ∧
      SectorLisp.X86.teletypeRequest final.bus.machine.arch=SectorLisp.X86.teletypeRequest before.bus.machine.arch ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=[0xcd] ∧ final.bus.machine.prefetch.nextOffset=152 ∧
      FullImageNativeEventReady before final := by
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have window := fullCompile_print_body_originalWindow (offset:=149) (length:=3) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImageMoveAhBytes 14 before.bus.machine 149 := by
    constructor
    · rw [cs];exact (window 0 (by decide)).trans (by decide)
    · rw [cs];exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let final := fullImageMoveAhReturned queued profiles 149 14 before
  have run := fullImage_move_ah_event_step queued profiles haltProfile waitProfile bytes fixed (by decide) queueIn
    (by cases queued <;> exact cursorIn) (by intro _;decide) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_move_ah_returned_core queued profiles 149 14 before bytes entry
  obtain ⟨actualArch,prefetch,regs,segments,memory,_,_,_⟩ := fullImage_move_ah_returned_frame profiles queued 149 14 before
  have arch : final.bus.machine.arch=SectorLisp.X86.putCharRequestState before.bus.machine.arch :=
    actualArch.trans (fullImage_move_ah_arch _ _)
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve :=
    pre.readonly_register_frame memory segments
      (by change final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .cx;rw [regs];rfl) rfl
      (by change final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp;rw [regs];rfl)
      (by change final.bus.machine.arch.regs .bx=before.bus.machine.arch.regs .bx;rw [regs];rfl) (by rw [arch];rfl)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have ready := fullImage_move_ah_returned_ready queued profiles 149 14 before quiet
  have cpu := fullImage_native_cpu_step_restrict (fullImage_move_ah_returned_cpu 14 queued profiles 149 before bytes entry) core
  have canonical : final.bus.machine.arch=SectorLisp.X86.putCharRequestState before.bus.machine.arch := arch
  have ip : final.bus.machine.arch.ip=151 := by rw [arch];change before.bus.machine.arch.ip+2=151;rw [entry];rfl
  have frame := SectorLisp.X86.put_char_request_frame before.bus.machine.arch
  have al : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    rw [arch];exact SectorLisp.X86.readByteReg_write_paired before.bus.machine.arch .ah 14
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 150)=0xcd := by
    rw [fullImageFreshTripleWord,fullImageRam_read16_highByte,cs]
    have address : SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 150+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 151 := by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
    rw [address];exact (window 2 (by decide)).trans (by decide)
  have queue : final.bus.machine.prefetch.bytes=[0xcd] := by
    rw [prefetch];cases queued
    all_goals change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 150)]= [0xcd]
    all_goals exact congrArg (fun byte : Byte => [byte]) high
  have cursor : final.bus.machine.prefetch.nextOffset=152 := by rw [prefetch];cases queued <;> rfl
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),canonical,ip,by rw [canonical];exact frame.1,al,
    by rw [canonical];exact frame.2.1,by rw [canonical];exact frame.2.2.2.2.2,
    by rw [canonical];rfl,by rw [canonical];rfl,by rw [canonical];rfl,common,words,queue,cursor,ready⟩


end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_put_char_request_any_cache_view_events
