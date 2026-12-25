import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageMoveAlBiosEvents
import SlispCompiler.Correctness.FullImageMoveAlExecutionFrames

/- Actual queued MOV165 submits the NIL-argument CR marker and reaches CALL167.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_nil_marker_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=165)
    (queueBefore : before.bus.machine.prefetch.bytes=[0xb0]) (cursorBefore : before.bus.machine.prefetch.nextOffset=166)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=167 ∧ SectorLisp.X86.readByteReg final.bus.machine.arch .al=13 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 13 ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xe8 167 168 := by
  have window := fullCompile_print_body_originalWindow (offset:=165) (length:=3) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImageMoveAlBytes 13 before.bus.machine 165 := by
    constructor
    · rw [pre.codeSegment]
      exact (window 0 (by decide)).trans (by decide)
    · rw [pre.codeSegment]
      exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_move_al_execution_resources true profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      queueBefore cursorBefore (by intro _;decide) platform quiet
  have cpu := fullImage_native_cpu_step_restrict (fullImage_move_al_returned_cpu 13 true profiles 165 before bytes entry) core
  have ip : final.bus.machine.arch.ip=167 := by rw [arch];change before.bus.machine.arch.ip+2=167;rw [entry];rfl
  have byte : SectorLisp.X86.readByteReg final.bus.machine.arch .al=13 := by
    rw [arch];exact SectorLisp.X86.readByteReg_write_same before.bus.machine.arch .al 13
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 13 := by
    rw [arch];exact SectorLisp.X86.print_replace_low _ _
  have regs : ∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    intro reg different;rw [arch];exact SectorLisp.X86.writeByteReg_other_word before.bus.machine.arch .al 13 reg different
  have word : fullImageFreshTripleWord before.bus.machine 166=0xe80d := by
    unfold fullImageFreshTripleWord SectorLisp.X86.read16
    rw [pre.codeSegment,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 166+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 167 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
    have low := window 1 (by decide);have high := window 2 (by decide)
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 166)=13 at low
    change before.bus.machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 167)=0xe8 at high
    rw [low,high];rfl
  have consumed : (fullImageMoveAlConsumed true before.bus.machine 165).prefetch={bytes:=[0xe8],nextOffset:=168} := by
    change (fullImageGcPairConsumed before.bus.machine 166 (fullImageFreshTripleWord before.bus.machine 166)).prefetch=_
    rw [word];rfl
  have queue : final.bus.machine.prefetch.bytes=[0xe8] := by rw [prefetch,consumed]
  have cursor : final.bus.machine.prefetch.nextOffset=168 := by rw [prefetch,consumed]
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),ip,byte,ax,regs,
    by rw [arch];rfl,by rw [arch];rfl,by rw [arch];rfl,common,loaded,words,ready.queued queue cursor ip⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_print_nil_marker_execution_bios_events
