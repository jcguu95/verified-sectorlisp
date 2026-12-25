import SlispCompiler.Correctness.FullImagePrintCellHeadBiosEvents
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame

/- Actual recursive head read without assuming DX is an environment pointer.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_cell_head_execution_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {pointer head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=126)
    (cell : AssemblyLisp.fetch semantic.eval pointer=some (head,tail))
    (pointerWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=128 ∧ final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr head ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImagePrintCellHeadReturned profiles before
  obtain ⟨run,cpu⟩ := fullCompile_print_cell_head_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have arch : final.bus.machine.arch=fullImagePrintCellHeadArch before.bus.machine.arch := fullImage_print_cell_head_returned_arch profiles before
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch := SectorLisp.X86.ArchitectureCore.base_step_lift cpu
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := .cpu cpu (.zero _ biosWorld)
  have memoryEq : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  have segmentsEq : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch];rfl
  have flagsEq : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have registers (reg : SectorLisp.X86.Reg) (distinct : reg≠.si) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch];simp [fullImagePrintCellHeadArch,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,fullImagePrintCellHeadReg,distinct]
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : fullImagePrintCellHeadValue before.bus.machine.arch=SectorLisp.X86.encodePtr head := by
    change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .si+0)=_
    have address : (before.bus.machine.arch.regs .si+0 : SectorLisp.X86.Word)=before.bus.machine.arch.regs .si := BitVec.add_zero _
    rw [address,pointerWord];exact fields.2.1
  have headWord : final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr head := by
    rw [arch];change fullImagePrintCellHeadValue before.bus.machine.arch=_;exact value
  have common := pre.readonly_register_frame memoryEq segmentsEq (registers .cx (by decide))
    (registers .bp (by decide)) (registers .sp (by decide)) (registers .bx (by decide))
    (congrArg (fun f : Flags => f.direction) flagsEq)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memoryEq];exact data i byte member
  have callers (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    simp only [SectorLisp.X86.loadWord,memoryEq,segmentsEq]
  have ip : final.bus.machine.arch.ip=128 := by rw [arch];change before.bus.machine.arch.ip+2=128;rw [entry];rfl
  have world : final.world=final.bus.machine.arch.memory := by rw [arch];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨world,rfl,rfl,(show final.bus.machine.prefetch.nextOffset=128 from rfl).trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,
      quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_print_cell_head_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_print_cell_head_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨final,_,run,cpu,core,bios,ip,headWord,registers,memoryEq,segmentsEq,flagsEq,common,loaded,callers,resumed⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_cell_head_execution_bios_events
