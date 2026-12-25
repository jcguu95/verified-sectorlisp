import SlispCompiler.Correctness.FullImageLodsbEvents
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame

/- Actual AC174 data load and naturally retained84/cursor176.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_atom_load_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=174)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageLodsbArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=175 ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+1 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=[0x84] ∧ final.bus.machine.prefetch.nextOffset=176 := by
  let final := fullImageLodsbReturned profiles before
  have window := fullCompile_print_body_originalWindow (offset:=174) (length:=2) compiled pre.runtimeWrites (Or.inr ⟨by decide,by decide⟩)
  have opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 174)=0xac := by
    rw [pre.codeSegment];exact (window 0 (by decide)).trans (by decide)
  have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 175)=0x84 := by
    rw [pre.codeSegment];exact (window 1 (by decide)).trans (by decide)
  have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xac := by
    unfold fullImageRetCodeAddress;rw [quiet.cursor,entry];exact opcode
  have run := fullImage_lodsb_event_step profiles haltProfile waitProfile quiet.queue actual pre.direction platform quiet.toNativeReady
  have arch : final.bus.machine.arch=fullImageLodsbArch before.bus.machine.arch := fullImage_lodsb_returned_arch profiles before
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch,fullImage_lodsb_arch]
    exact ⟨false,fullCompile_print_atom_site_step .load false compiled pre.runtimeWrites pre.codeSegment entry (by decide) (by decide)⟩
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have regs (reg : SectorLisp.X86.Reg) (ax : reg≠.ax) (si : reg≠.si) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch];simp [fullImageLodsbArch,ExecutionData.advance,SectorLisp.X86.lodsbData,
      SectorLisp.X86.writeByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.setReg,SectorLisp.X86.setIp,ax,si]
  have common := pre.readonly_register_frame memory segments (regs .cx (by decide) (by decide))
    (regs .bp (by decide) (by decide)) (regs .sp (by decide) (by decide)) (regs .bx (by decide) (by decide))
    (congrArg SectorLisp.X86.Flags.direction flags)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have ip : final.bus.machine.arch.ip=175 := by rw [arch];change before.bus.machine.arch.ip+1=175;rw [entry];rfl
  have al : SectorLisp.X86.readByteReg final.bus.machine.arch .al=before.bus.machine.arch.memory (fullImageLodsbAddress before.bus.machine.arch) := by
    rw [arch];exact SectorLisp.X86.lodsbData_value before.bus.machine.arch
  have si : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+1 := by
    rw [arch];simp [fullImageLodsbArch,ExecutionData.advance,SectorLisp.X86.lodsbData,
      SectorLisp.X86.stringDelta,SectorLisp.X86.setReg,SectorLisp.X86.setIp,pre.direction]
  have address : SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 174+1=
      SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) 175 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have word : fullImageRetCodeWord before.bus.machine=0x84ac := by
    unfold fullImageRetCodeWord fullImageRetCodeAddress SectorLisp.X86.read16
    rw [quiet.cursor,entry,address,opcode,following];rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    unfold PrefetchBus.target
    rw [quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have prefetch : final.bus.machine.prefetch=(fullImageFreshByteConsumed true before.bus.machine).prefetch := rfl
  have queues : final.bus.machine.prefetch.bytes=[0x84] ∧ final.bus.machine.prefetch.nextOffset=176 := by
    rw [prefetch];simp [fullImageFreshByteConsumed,aligned,word,quiet.cursor,entry,BusAccess.highByte]
  exact ⟨final,_,run,cpu,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),arch,
    ip,al,si,regs,memory,segments,flags,common,loaded,words,
    fullImage_lodsb_returned_ready profiles before quiet.toNativeReady,queues.1,queues.2⟩

end SlispCompiler.Correctness
