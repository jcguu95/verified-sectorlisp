import SlispCompiler.Correctness.FullImageGcAdjustParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcAdjustWrittenArch (isAdd : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.setReg (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word (fullImageGcAdjustOperation isAdd) (before.regs .ax)
      (before.regs (fullImageGcAdjustReg isAdd)) before.flags false)) .ax
    (Arithmetic.aluResult .word (fullImageGcAdjustOperation isAdd) (before.regs .ax)
      (before.regs (fullImageGcAdjustReg isAdd)) before.flags.carry)

def fullImageGcAdjustArch (isAdd : Bool) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (fullImageGcAdjustWrittenArch isAdd before) 2

theorem fullImage_gc_adjust_arch (isAdd : Bool) (before : ArchitecturalState) :
    fullImageGcAdjustArch isAdd before = SectorLisp.X86.execute
      (.alu (fullImageGcAdjustCoreOperation isAdd) (.reg .ax) (.reg (fullImageGcAdjustReg isAdd))) 2 before := by
  unfold fullImageGcAdjustArch fullImageGcAdjustWrittenArch
  cases isAdd
  · simp only [fullImageGcAdjustOperation,fullImageGcAdjustCoreOperation,fullImageGcAdjustReg,Bool.false_eq_true,ite_false,ite_true]
    rw [fullImageGc_sub_word_flags,fullImageGc_sub_word_result]
    rfl
  · simp only [fullImageGcAdjustOperation,fullImageGcAdjustCoreOperation,fullImageGcAdjustReg,Bool.false_eq_true,ite_false,ite_true]
    rw [fullImageGc_add_word_flags,fullImageGc_add_word_result]
    rfl

/-- Both reads use original registers; the arithmetic write updates AX and flags
without a data bus effect. Fetch and retirement are separate actual epochs. -/
theorem fullImage_gc_adjust_action (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageGcAdjustDecoded isAdd).instruction
      before before.memory [] (fullImageGcAdjustArch isAdd before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.aluWrite (fullImageGcAdjustOperation isAdd) .word (.reg .ax)
      (.operand (.reg (fullImageGcAdjustReg isAdd))) before (fullImageGcAdjustWrittenArch isAdd before)
      before.memory before.memory before.memory before.memory (before.regs .ax) (before.regs (fullImageGcAdjustReg isAdd))
      [] [] [] false (by cases isAdd <;> rfl) (OperandBus.Read.wordRegister .ax before.memory)
      (ArithmeticBus.ReadSource.operand (.reg (fullImageGcAdjustReg isAdd) : Operand .word) _ _ _ []
        (OperandBus.Read.wordRegister (fullImageGcAdjustReg isAdd) before.memory))
      (OperandBus.Write.wordRegister .ax _ before.memory))

def fullImageGcAdjustData (isAdd : Bool) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageFreshTwoConsumed before.bus.machine (fullImageGcAdjustSite isAdd)}
    before.bus.machine.arch.memory []
def fullImageGcAdjustRetired (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageGcAdjustDecoded isAdd).instruction before.bus.machine
    (fullImageGcAdjustData isAdd before) (fullImageGcAdjustArch isAdd before.bus.machine.arch)
def fullImageGcAdjustReturned (isAdd : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcAdjustRetired isAdd profiles before) before.inputs

theorem fullCompile_gc_adjust_event_step {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (isAdd : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = fullImageGcAdjustSite isAdd)
    (owner : before.bus.machine.busOwner = .cpu) (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory) (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine (fullImageGcAdjustSite isAdd)) [] [] before.inputs))
      (.ordinary (fullImageGcAdjustReturned isAdd profiles before)) := by
  let parsed := fullCompile_gc_adjust_parsed isAdd compiled runtime cs fresh next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImageGcAdjustRetired isAdd profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle ack none []
      (fullImageGcAdjustData isAdd before) (fullImageGcAdjustArch isAdd before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (fullImage_gc_adjust_action isAdd profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by refine ⟨noReset,previousReset,?_⟩;rw [running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageGcAdjustRetired isAdd profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullCompile_gc_adjust_returned_core {text : String} {image : Image} (isAdd : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = fullImageGcAdjustSite isAdd) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageGcAdjustReturned isAdd profiles before).bus.machine.arch := by
  change SectorLisp.X86.ArchitectureCore.Step _ (fullImageGcAdjustArch isAdd before.bus.machine.arch)
  rw [fullImage_gc_adjust_arch]
  have window := fullCompile_gcAdjust_originalWindow compiled runtime
  cases isAdd
  · exact runtimeOriginalWindow_gcAdjust_step_324 window cs entry
  · exact runtimeOriginalWindow_gcAdjust_step_326 window cs entry

end SlispCompiler.Correctness
