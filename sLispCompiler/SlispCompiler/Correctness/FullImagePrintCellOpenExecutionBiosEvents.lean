import SlispCompiler.Correctness.FullImagePrintRuntimeSitesCpu
import SlispCompiler.Correctness.FullImageMoveAlBiosEvents
import SlispCompiler.Correctness.FullImageMoveAlExecutionFrames

/- Actual MOV122 submits '(' and reaches PUSH124 with the original cell in SI.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_open_execution_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=122)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=124 ∧ SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 40 ∧
      (∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have window := fullCompile_print_body_originalWindow (offset:=122) (length:=2) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImageMoveAlBytes 40 before.bus.machine 122 := by
    constructor
    · rw [pre.codeSegment]
      exact (window 0 (by decide)).trans (by decide)
    · rw [pre.codeSegment]
      exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,loaded,prefetch,words,ready⟩ :=
    fullImage_move_al_execution_resources false profiles haltProfile waitProfile pre data bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_cpu_step_restrict (fullImage_move_al_returned_cpu 40 false profiles 122 before bytes entry) core
  have ip : final.bus.machine.arch.ip=124 := by rw [arch];change before.bus.machine.arch.ip+2=124;rw [entry];rfl
  have byte : SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 := by
    rw [arch];exact SectorLisp.X86.readByteReg_write_same before.bus.machine.arch .al 40
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 40 := by
    rw [arch];exact SectorLisp.X86.print_replace_low _ _
  have regs : ∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    intro reg different;rw [arch];exact SectorLisp.X86.writeByteReg_other_word before.bus.machine.arch .al 40 reg different
  have queue : final.bus.machine.prefetch.bytes=[] := by rw [prefetch];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch,arch]
    change (BitVec.ofNat 16 122 : Word)+2=before.bus.machine.arch.ip+2
    rw [entry]
    decide
  exact ⟨final,event,run,cpu,core,.cpu cpu (.zero _ world),ip,byte,ax,regs,
    by rw [arch];rfl,by rw [arch];rfl,by rw [arch];rfl,common,loaded,words,ready.fresh queue cursor⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_print_cell_open_execution_bios_events
