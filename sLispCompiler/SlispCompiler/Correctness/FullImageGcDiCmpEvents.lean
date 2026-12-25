import SlispCompiler.Correctness.FullImageGcDiFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcDiCmpArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word .cmp (before.regs .di) (before.regs .dx) before.flags false)) 2

theorem fullImageGc_di_cmp_arch (before : ArchitecturalState) :
    fullImageGcDiCmpArch before = SectorLisp.X86.RuntimeCore.execute false nativeGcDiCmpInstruction 2 before := by
  unfold fullImageGcDiCmpArch
  rw [fullImageGc_guard_cmp_flags]
  rfl

theorem fullImageGc_di_cmp_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageGcDiCmpDecoded.instruction
      before before.memory [] (fullImageGcDiCmpArch before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.compare .word (.reg .di) (.operand (.reg .dx)) before before.memory before.memory before.memory
      (before.regs .di) (before.regs .dx) [] [] (OperandBus.Read.wordRegister .di before.memory)
      (ArithmeticBus.ReadSource.operand (.reg .dx : Operand .word) _ _ _ [] (OperandBus.Read.wordRegister .dx before.memory)))

def fullImageGcDiCmpData (target : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageGcDiCmpConsumed before.bus.machine target} before.bus.machine.arch.memory []

def fullImageGcDiCmpRetired (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcDiCmpDecoded.instruction before.bus.machine (fullImageGcDiCmpData target before)
    (fullImageGcDiCmpArch before.bus.machine.arch)

def fullImageGcDiCmpReturned (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcDiCmpRetired profiles target before) before.inputs

theorem fullCompile_gc_di_cmp_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+12))
    (owner : before.bus.machine.busOwner = .cpu) (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory) (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcDiCmpFetchEvents before.bus.machine target) [] [] before.inputs))
      (.ordinary (fullImageGcDiCmpReturned profiles target before)) := by
  let parsed := fullCompile_gc_di_cmp_fresh_parsed compiled code cs found fresh next owner
  have dataArch : (fullImageGcDiCmpData target before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageGcDiCmpData fullImageGcDiCmpConsumed
    split <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageGcDiCmpRetired profiles target before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge none []
      (fullImageGcDiCmpData target before) (fullImageGcDiCmpArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageGcDiCmpDecoded.instruction
          (fullImageGcDiCmpData target before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageGc_di_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageGcDiCmpRetired profiles target before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_di_cmp_returned_frame (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch = fullImageGcDiCmpArch before.bus.machine.arch ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.prefetch = (fullImageGcDiCmpConsumed before.bus.machine target).prefetch ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageGcDiCmpReturned profiles target before).world = before.bus.machine.arch.memory ∧
    (fullImageGcDiCmpReturned profiles target before).inputs = before.inputs := by
  unfold fullImageGcDiCmpReturned fullImageGcDiCmpRetired fullImageGcDiCmpData fullImageGcDiCmpConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_di_cmp_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageGcDiCmpReturned profiles target before).bus.machine.arch := by
  rw [(fullImageGc_di_cmp_returned_frame profiles target before).1,fullImageGc_di_cmp_arch]
  obtain ⟨selected,oldTarget,selectedFound,oldFound,baseBound,bytes⟩ := fullCompile_nativeGcDiCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  exact nativeGc_diCmp_step (nativeGcDiCmpBranchLoaded_of_code baseBound bytes code) cs entry

theorem fullImageGc_di_cmp_returned_carry (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.flags.carry =
      decide ((before.bus.machine.arch.regs .di).toNat < (before.bus.machine.arch.regs .dx).toNat) := by
  rw [(fullImageGc_di_cmp_returned_frame profiles target before).1,fullImageGc_di_cmp_arch]
  rfl

theorem fullCompile_gc_di_cmp_returned_queue {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    (fullImageGcDiCmpReturned profiles target before).bus.machine.prefetch.bytes = (if target % 2 = 0 then [] else [0x72]) ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if target % 2 = 0 then 14 else 15)) := by
  rw [(fullImageGc_di_cmp_returned_frame profiles target before).2.1]
  have word := (fullCompile_gc_di_cmp_words compiled code cs found).2
  by_cases even : target % 2 = 0
  · simp only [fullImageGcDiCmpConsumed,even,ite_true]
    exact ⟨rfl,(BitVec.ofNat_add_ofNat (target+12) 2).trans (congrArg (BitVec.ofNat 16) (by omega))⟩
  · simp only [fullImageGcDiCmpConsumed,even,ite_false]
    have cur : (BitVec.ofNat 16 (target+12) : Word)+1 = BitVec.ofNat 16 (target+13) :=
      (BitVec.ofNat_add_ofNat (target+12) 1).trans (congrArg (BitVec.ofNat 16) (by omega))
    refine ⟨?_,?_⟩
    · simp only [fullImageFreshOddPairConsumed,fullImageGcPairConsumed,cur,word]
      rfl
    · change (BitVec.ofNat 16 (target+12) : Word)+1+2 = BitVec.ofNat 16 (target+15)
      rw [cur]
      exact (BitVec.ofNat_add_ofNat (target+13) 2).trans (congrArg (BitVec.ofNat 16) (by omega))

end SlispCompiler.Correctness
