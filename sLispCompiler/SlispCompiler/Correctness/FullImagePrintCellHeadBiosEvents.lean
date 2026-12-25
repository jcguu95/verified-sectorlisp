import SlispCompiler.Correctness.FullImagePrintCellHeadParse
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
import SlispCompiler.Correctness.FullImageNativeEventReady

/- Actual MOV126 source head, same read epoch/CPU and current resources.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImagePrintCellHeadData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 126} before.bus.machine.arch.memory []
def fullImagePrintCellHeadRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePrintCellHeadDecoded.instruction before.bus.machine
    (fullImagePrintCellHeadData before) (fullImagePrintCellHeadArch before.bus.machine.arch)
def fullImagePrintCellHeadReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePrintCellHeadRetired profiles before) before.inputs

theorem fullImage_print_cell_head_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePrintCellHeadReturned profiles before).bus.machine.arch=fullImagePrintCellHeadArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImagePrintCellHeadDecoded.instruction before.bus.machine
    {(fullImagePrintCellHeadData before).bus.machine with arch:=fullImagePrintCellHeadArch before.bus.machine.arch} .completed profiles.trapSampling

theorem fullCompile_print_cell_head_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (entry : before.bus.machine.arch.ip=126)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 126)
        (fullImageGcReadEpochEvents (fullImagePrintCellHeadBeats before.bus.machine.arch))
        (fullImagePrintCellHeadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePrintCellHeadReturned profiles before)) ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePrintCellHeadReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_print_cell_head_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImagePrintCellHeadData before).bus before.inputs.hold=none := by
    simpa [fullImagePrintCellHeadData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImagePrintCellHeadData before)
    (fullImagePrintCellHeadAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePrintCellHeadBeats before.bus.machine.arch))
      (fullImagePrintCellHeadBeats before.bus.machine.arch) (fullImagePrintCellHeadRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePrintCellHeadData before) (fullImagePrintCellHeadArch before.bus.machine.arch) rfl history
      (fullImage_print_cell_head_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePrintCellHeadReturned profiles before)) := RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImagePrintCellHeadRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImagePrintCellHeadReturned profiles before).bus.machine.arch := by
    rw [fullImage_print_cell_head_returned_arch,fullImage_print_cell_head_arch]
    exact ⟨false,fullCompile_print_list_site_step .head false compiled runtime cs entry⟩
  exact ⟨run,cpu⟩

theorem fullImage_print_cell_head_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePrintCellHeadReturned profiles before).bus
      (fullImagePrintCellHeadReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePrintCellHeadReturned,InputControl.afterInstruction,fullImagePrintCellHeadRetired,
    ExecutionPhases.retire,fullImagePrintCellHeadData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageFreshTwoConsumed,fullImagePrintCellHeadDecoded,Retirement.finishData,
    Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_print_cell_head_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePrintCellHeadReturned profiles before).bus.machine.arch.flags
      (fullImagePrintCellHeadReturned profiles before).bus.machine.pending
      (fullImagePrintCellHeadReturned profiles before).bus.machine.recognition
      (fullImagePrintCellHeadReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePrintCellHeadReturned,InputControl.afterInstruction,fullImagePrintCellHeadRetired,ExecutionPhases.retire,
      fullImagePrintCellHeadData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImagePrintCellHeadDecoded,fullImagePrintCellHeadArch,ExecutionData.advance,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Actual 8B34 reads the source CAR, changes SI, and preserves every stack word. -/
theorem fullCompile_print_cell_head_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment pointer head tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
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
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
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
    (registers .dx (by decide)) (congrArg (fun f : Flags => f.direction) flagsEq)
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
