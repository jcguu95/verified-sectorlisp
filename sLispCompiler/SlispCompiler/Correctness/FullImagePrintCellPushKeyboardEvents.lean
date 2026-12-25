import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImagePrintCellPushStubBiosEvents
import SlispCompiler.Correctness.FullImagePrintCellPushExecutionResources

/- Real recursive PUSH124 with source tail and BIOS-stub preservation.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_push_keyboard_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {pointer head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory} {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=124)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (head,tail))
    (pointerWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=126 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  let final := fullImagePrintCellPushReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_print_cell_push_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have arch : final.bus.machine.arch=fullImagePrintCellPushArch before.bus.machine.arch := fullImage_print_cell_push_returned_arch profiles before
  have cpu := fullCompile_print_cell_push_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : fullImagePrintCellPushValue before.bus.machine.arch=SectorLisp.X86.encodePtr tail := by
    change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .bx+before.bus.machine.arch.regs .si+0)=_
    have address : before.bus.machine.arch.regs .bx+before.bus.machine.arch.regs .si+0=SectorLisp.X86.encodePtr pointer+2 := by
      rw [pre.bx,pointerWord]
      simp [BitVec.add_comm]
    rw [address]
    exact fields.2.2
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr tail := by
    rw [arch,fullImage_print_cell_push_saved,value]
  have common : FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve := by
    rw [arch];exact fullImage_print_cell_push_execution_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,by rw [offset];have := pre.room.upper;omega⟩
  have stubStored := fullImage_teletype_stub_stack_store stub ss
    (show (before.bus.machine.arch.regs .sp-2).toNat+1<32768 by rw [offset];have := pre.room.upper;omega)
    (fullImagePrintCellPushValue before.bus.machine.arch)
  have stubFinal : FullImageTeletypeStubLoaded final.bus.machine.arch :=
    stubStored.memory_frame (by rw [arch,fullImage_print_cell_push_memory])
  have keyboardFinal : FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
    have stored := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
      (value:=fullImagePrintCellPushValue before.bus.machine.arch) ss (by rw [offset];have := pre.room.upper;omega)
    exact stored.memory_frame (by rw [arch,fullImage_print_cell_push_memory])
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    have stored := data.fullImage_stack_store compiled layout (value:=fullImagePrintCellPushValue before.bus.machine.arch) (by rw [offset];omega)
    intro i byte member;rw [arch,fullImage_print_cell_push_memory];exact stored i byte member
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_print_cell_push_caller_word ss lower pre.room.upper above bounded
  have ip : final.bus.machine.arch.ip=126 := by rw [arch];change before.bus.machine.arch.ip+2=126;rw [entry];rfl
  have world : final.world=final.bus.machine.arch.memory := by rw [arch,fullImage_print_cell_push_memory];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨world,rfl,rfl,(show final.bus.machine.prefetch.nextOffset=126 from rfl).trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,
      quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_print_cell_push_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_print_cell_push_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,fullImage_native_cpu_step_restrict cpu core,core,bios,ip,?_,?_,saved,common,loaded,callers,resumed,stubFinal,keyboardFinal⟩
  · rw [arch];rfl
  · intro reg distinct;rw [arch]
    simp [fullImagePrintCellPushArch,fullImagePrintCellPushInstruction,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cell_push_keyboard_events
