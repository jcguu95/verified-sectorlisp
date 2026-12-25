import SlispCompiler.Correctness.FullImageNativeCallerReturnBoundarySourceEvents
import SlispCompiler.Correctness.FullImageListNilReturn
import SlispCompiler.Correctness.FullImageXorAxBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
private theorem list_nil_value_register (before : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) (different : reg≠.ax) :
    (fullImageListNilValue before).regs reg=before.regs reg := by
  simp [fullImageListNilValue,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.wordXorData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.setFlags,different]
/- Actual original371 XOR AX and naturally queued373 RET. The original
   current caller bound permits SP32766 and the returned state SP32768.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_nil_return_boundary_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=371)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=2 ∧ SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ reg : SectorLisp.X86.Reg,reg≠.ax → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have window := fullCompile_listNil_originalWindow compiled pre.runtimeWrites
  have cs := pre.codeSegment
  have xor0 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 371)=0x31 := by
    rw [cs];exact (window 0 (by decide)).trans (by decide)
  have xor1 : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 372)=0xc0 := by
    rw [cs];exact (window 1 (by decide)).trans (by decide)
  have retByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 373)=0xc3 := by
    rw [cs];exact (window 2 (by decide)).trans (by decide)
  have bytes : FullImageXorAxBytes before.bus.machine 371 := ⟨xor0,xor1⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let middle := fullImageXorAxReturned false profiles 371 false before
  have xorRun := fullImage_xor_ax_event_step (auxiliary:=false) false profiles haltProfile waitProfile bytes fixed (by decide)
    quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have xorCpu := fullImage_xor_ax_returned_cpu false profiles 371 false before bytes entry
  obtain ⟨arch,prefetch,xorRegisters,segments,memory,xorIp,xorWorld,xorInputs⟩ := fullImage_xor_ax_returned_frame profiles false 371 false before
  have canonical : middle.bus.machine.arch=fullImageListNilValue before.bus.machine.arch := arch.trans (fullImage_xor_ax_arch false _)
  have registers (reg : SectorLisp.X86.Reg) (different : reg≠.ax) : middle.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [canonical];exact list_nil_value_register _ reg different
  have middleSp := registers .sp (by decide)
  have middleDirection : middle.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [canonical];rfl
  have middlePre := pre.scratch_readonly compiled memory segments (registers .cx (by decide)) (registers .bp (by decide))
    middleSp (registers .bx (by decide)) middleDirection
  have middleIp : middle.bus.machine.arch.ip=373 := by rw [xorIp,entry];rfl
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 372)=0xc3 :=
    ((fullImageCode_word_bytes before.bus.machine 372 fixed (by decide)).2.trans retByte)
  have retQueue : middle.bus.machine.prefetch.bytes=[0xc3] := by
    rw [prefetch]
    change [BusAccess.highByte (fullImageFreshTripleWord before.bus.machine 372)]=[0xc3]
    rw [high]
  have retCursor : middle.bus.machine.prefetch.nextOffset=middle.bus.machine.arch.ip+1 := by rw [prefetch,middleIp];rfl
  have retOpcode : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0xc3 := by
    rw [memory,segments,middleIp];exact retByte
  have middleReady := fullImage_xor_ax_returned_ready false profiles 371 false before quiet.toNativeReady
  obtain ⟨final,retEvent,retRun,retCore,retCpu,retBios,retArch,retIp,retSp,retRegs,retWords,retQuiet⟩ :=
    fullImage_native_caller_ret_source_events world true profiles haltProfile waitProfile retOpcode retQueue retCursor platform middleReady.at_final
  have retMemory : final.bus.machine.arch.memory=middle.bus.machine.arch.memory := by rw [retArch];rfl
  have retSegments : final.bus.machine.arch.segments=middle.bus.machine.arch.segments := by rw [retArch];rfl
  have retRegisters : final.bus.machine.arch.regs=(SectorLisp.X86.setReg middle.bus.machine.arch .sp (middle.bus.machine.arch.regs .sp+2)).regs := by
    rw [retArch];rfl
  have retDirection : final.bus.machine.arch.flags.direction=middle.bus.machine.arch.flags.direction := by rw [retArch];rfl
  have resources := middlePre.return_boundary_restore retMemory retSegments retRegisters retDirection
  have finalMemory := retMemory.trans memory
  have finalSegments := retSegments.trans segments
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [retIp,middleSp];unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have result : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 0) := by
    rw [retRegs .ax (by decide),canonical]
    simp [fullImageListNilValue,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
      SectorLisp.X86.wordXorData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.setFlags,SectorLisp.X86.encodePtr]
  have finalRegs (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) (notSp : reg≠.sp) := (retRegs reg notSp).trans (registers reg notAx)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [finalMemory,finalSegments]
  have xorBios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch middle.bus.machine.arch world world [] := .cpu xorCpu (.zero _ world)
  have bios := SectorLisp.X86.bios_execution_append xorBios retBios
  simp only [List.nil_append] at bios
  exact ⟨final,[_,retEvent],.next xorRun (.next retRun (.refl _)),rfl,SectorLisp.X86.bios_execution_steps bios,bios,
    resources,keyboard.memory_frame finalMemory,ip,by rw [retSp,middleSp],result,finalMemory,finalSegments,finalRegs,words,
    (middleReady.trans retQuiet.toNativeReady).fresh retQuiet.queue retQuiet.cursor⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_nil_return_boundary_source_events
