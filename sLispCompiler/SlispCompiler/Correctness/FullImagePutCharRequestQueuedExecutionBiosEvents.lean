import SlispCompiler.Correctness.FullImagePutCharRequestExecutionBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual retained B4 at149. Aided by Muse Spark and Codex. -/
theorem fullCompile_put_char_request_queued_execution_resources (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=149)
    (platform : environment.platform=OperandBus.ramPlatform) (queue : before.bus.machine.prefetch.bytes=if queued then [0xb4] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=if queued then 150 else 149)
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
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=[0xcd] ∧ final.bus.machine.prefetch.nextOffset=152 ∧
      FullImageNativeEventReady before final := by
  have window := fullCompile_print_body_originalWindow (offset:=149) (length:=3) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImageMoveAhBytes 14 before.bus.machine 149 := by
    constructor
    · rw [pre.codeSegment];exact (window 0 (by decide)).trans (by decide)
    · rw [pre.codeSegment];exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_move_ah_execution_resources queued profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      queue (by cases queued <;> exact cursor) (by intro _;decide) platform quiet
  have cpu := fullImage_native_cpu_step_restrict (fullImage_move_ah_returned_cpu 14 false profiles 149 before bytes entry) core
  have canonical : final.bus.machine.arch=SectorLisp.X86.putCharRequestState before.bus.machine.arch := arch
  have ip : final.bus.machine.arch.ip=151 := by rw [arch];change before.bus.machine.arch.ip+2=151;rw [entry];rfl
  have frame := SectorLisp.X86.put_char_request_frame before.bus.machine.arch
  have al : SectorLisp.X86.readByteReg final.bus.machine.arch .al=SectorLisp.X86.readByteReg before.bus.machine.arch .al := by
    rw [arch];exact SectorLisp.X86.readByteReg_write_paired before.bus.machine.arch .ah 14
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 150)=0xcd := by
    rw [fullImageFreshTripleWord,fullImageRam_read16_highByte,pre.codeSegment]
    have address : SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 150+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 151 := by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
    rw [address];exact (window 2 (by decide)).trans (by decide)
  have queue : final.bus.machine.prefetch.bytes=[0xcd] := by
    rw [prefetch];cases queued
    all_goals change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 150)]=[0xcd]
    all_goals exact congrArg (fun byte : Byte => [byte]) high
  have cursor : final.bus.machine.prefetch.nextOffset=152 := by rw [prefetch];cases queued <;> rfl
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),canonical,ip,by rw [canonical];exact frame.1,al,
    by rw [canonical];exact frame.2.1,by rw [canonical];exact frame.2.2.2.2.2,
    by rw [canonical];rfl,by rw [canonical];rfl,by rw [canonical];rfl,common,loaded,words,queue,cursor,ready⟩



end SlispCompiler.Correctness
