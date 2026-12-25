import SlispCompiler.Correctness.FullImageGcPatchFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

def fullImageGcPatchArch (before : ArchitecturalState) (target : Nat) : ArchitecturalState :=
  fullImageGcPatchAfter before target

theorem fullImageGc_patch_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) (target : Nat) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3
      (fullImageNearJumpDecoded (fullImageGcPatchDisplacement target)).instruction
      before before.memory [] (fullImageGcPatchArch before target) before.memory := by
  exact ExecutionData.Action.jump _ _ _ _ _ _
    (JumpBus.Action.nearRelative before before.memory (fullImageGcPatchDisplacement target))

def fullImageGcPatchData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshTripleConsumed before.bus.machine 304 }
    before.bus.machine.arch.memory []

def fullImageGcPatchRetired (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNearJumpDecoded (fullImageGcPatchDisplacement target)).instruction
    before.bus.machine (fullImageGcPatchData before) (fullImageGcPatchArch before.bus.machine.arch target)

def fullImageGcPatchReturned (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcPatchRetired profiles target before) before.inputs

/-- Actual compiler patch bytes, RAM refill/consumption and JMP retirement
share one step. The callee/guard destination is resolved by the compiler. -/
theorem fullCompile_gc_patch_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 304)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTripleEvents before.bus.machine 304) [] [] before.inputs))
      (.ordinary (fullImageGcPatchReturned profiles target before)) := by
  let parsed := fullCompile_gc_patch_fresh_parsed compiled runtime cs found fresh next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageGcPatchRetired profiles target before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageGcPatchData before)
      (fullImageGcPatchArch before.bus.machine.arch target) rfl
      (EpochInput.Steps.refl (fullImageGcPatchData before) before.inputs noReset)
      (fullImageGc_patch_action profiles before.bus.machine.arch target)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageGcPatchRetired profiles target before) before.inputs canOperate boundary running decision epoch)

theorem fullCompile_gc_patch_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = 304) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcPatchReturned profiles target before).bus.machine.arch := by
  apply patchedRuntime_selectedPatch_step
    (offset := 304) (length := 4) (label := 7)
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (loaded := runtime) (cs := cs) (ip := entry) (found := found)
    (lengthBound := by decide) (runtimeBound := by decide)
  intro runtime index built bound
  exact buildRuntime_gcPatch_getElem? found built (by omega)

def fullImageNearJumpReturned (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before
    (ExecutionPhases.retire profiles (fullImageNearJumpDecoded displacement).instruction before.bus.machine
      (fullImageGcPatchData before) (SectorLisp.X86.setIp before.bus.machine.arch
        (before.bus.machine.arch.ip+BitVec.ofNat 16 3+displacement))) before.inputs

theorem fullImageNearJump_returned_frame (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) :
    (fullImageNearJumpReturned profiles displacement before).bus.machine.prefetch.bytes = [] ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+displacement ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+displacement ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageNearJumpReturned profiles displacement before).world = before.bus.machine.arch.memory ∧
    (fullImageNearJumpReturned profiles displacement before).inputs = before.inputs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageGc_patch_returned_frame (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) :
    (fullImageGcPatchReturned profiles target before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+fullImageGcPatchDisplacement target ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+fullImageGcPatchDisplacement target ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageGcPatchReturned profiles target before).world = before.bus.machine.arch.memory ∧
    (fullImageGcPatchReturned profiles target before).inputs = before.inputs :=
  fullImageNearJump_returned_frame profiles (fullImageGcPatchDisplacement target) before

theorem fullImageGc_patch_returned_ip (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 304) :
    (fullImageGcPatchReturned profiles target before).bus.machine.arch.ip = BitVec.ofNat 16 target := by
  change before.bus.machine.arch.ip+3+fullImageGcPatchDisplacement target = _
  rw [entry]
  change (307 : Word)+fullImageGcPatchDisplacement target = BitVec.ofNat 16 target
  apply BitVec.eq_of_toNat_eq
  simp only [fullImageGcPatchDisplacement,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (307 : Word).toNat = 307 by rfl]
  omega

theorem fullImageGcPatchReturned_decision (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcPatchReturned profiles target before).bus.machine.arch.flags
      (fullImageGcPatchReturned profiles target before).bus.machine.pending
      (fullImageGcPatchReturned profiles target before).bus.machine.recognition
      (fullImageGcPatchReturned profiles target before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcPatchReturned,InputControl.afterInstruction,fullImageGcPatchRetired,
      ExecutionPhases.retire,fullImageGcPatchData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTripleConsumed,fullImageNearJumpDecoded,fullImageGcPatchArch,fullImageGcPatchAfter,
      SectorLisp.X86.RuntimeCore.execute,Retirement.finishData,Retirement.needsQueueReset,
      Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,Prefetch.reinitialize,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcPatchReturned_noGrant (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcPatchReturned profiles target before).bus
      (fullImageGcPatchReturned profiles target before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcPatchReturned,InputControl.afterInstruction,
    fullImageGcPatchRetired,ExecutionPhases.retire,fullImageNearJumpDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageGcPatchData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageFreshTripleConsumed,unlocked] using noGrant

theorem fullImageNearJump_returned_control (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) :
    (fullImageNearJumpReturned profiles displacement before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.mode = .running ∧
    (fullImageNearJumpReturned profiles displacement before).previousReset = before.previousReset ∧
    (fullImageNearJumpReturned profiles displacement before).phase = before.phase ∧
    (fullImageNearJumpReturned profiles displacement before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNearJumpReturned profiles displacement before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.locked = false ∧
    (fullImageNearJumpReturned profiles displacement before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageGc_patch_returned_control (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) :
    (fullImageGcPatchReturned profiles target before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.mode = .running ∧
    (fullImageGcPatchReturned profiles target before).previousReset = before.previousReset ∧
    (fullImageGcPatchReturned profiles target before).phase = before.phase ∧
    (fullImageGcPatchReturned profiles target before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcPatchReturned profiles target before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.locked = false ∧
    (fullImageGcPatchReturned profiles target before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  fullImageNearJump_returned_control profiles (fullImageGcPatchDisplacement target) before

theorem fullImageNearJump_returned_stack_word (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageNearJumpReturned profiles displacement before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := rfl

theorem fullImageGc_patch_returned_stack_word (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageGcPatchReturned profiles target before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
  fullImageNearJump_returned_stack_word profiles (fullImageGcPatchDisplacement target) before offset

theorem fullImageNearJump_returned_return_word (profiles : ExecutionData.Profiles) (displacement : Word)
    (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageNearJumpReturned profiles displacement before).bus.machine.arch .ss
      ((fullImageNearJumpReturned profiles displacement before).bus.machine.arch.regs .sp) =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := rfl

theorem fullImageGc_patch_returned_return_word (profiles : ExecutionData.Profiles) (target : Nat)
    (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageGcPatchReturned profiles target before).bus.machine.arch .ss
      ((fullImageGcPatchReturned profiles target before).bus.machine.arch.regs .sp) =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) :=
  fullImageNearJump_returned_return_word profiles (fullImageGcPatchDisplacement target) before

end SlispCompiler.Correctness
