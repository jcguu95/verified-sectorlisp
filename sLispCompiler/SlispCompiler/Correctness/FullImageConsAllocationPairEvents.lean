import SlispCompiler.Correctness.FullImageConsAllocationPairParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

namespace FullImageConsAllocationPairKind
def arch : FullImageConsAllocationPairKind → ArchitecturalState → ArchitecturalState
  | .xchg, st => SectorLisp.X86.execute (.xchgReg .cx .di) 2 st
  | .first, st => fullImageConsStoreArch false st
  | .second, st => fullImageConsStoreArch true st
def world : FullImageConsAllocationPairKind → ArchitecturalState → Memory
  | .xchg, st => st.memory
  | .first, st => fullImageConsStoreWorld false st
  | .second, st => fullImageConsStoreWorld true st
def beats : FullImageConsAllocationPairKind → ArchitecturalState → List BusAccess.Beat
  | .xchg, _ => []
  | .first, st => fullImageConsStoreBeats false st
  | .second, st => fullImageConsStoreBeats true st
end FullImageConsAllocationPairKind

theorem fullImageCons_allocation_pair_arch (kind : FullImageConsAllocationPairKind) (st : ArchitecturalState) :
    kind.arch st = SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction 2 st := by
  cases kind with
  | xchg =>
      have same : SectorLisp.X86.setReg (SectorLisp.X86.setReg st .cx (st.regs .di)) .di (st.regs .cx) =
          SectorLisp.X86.setReg (SectorLisp.X86.setReg st .di (st.regs .cx)) .cx (st.regs .di) := by
        unfold SectorLisp.X86.setReg
        congr 1
        funext r
        cases r <;> rfl
      change SectorLisp.X86.setIp (SectorLisp.X86.setReg (SectorLisp.X86.setReg st .cx (st.regs .di)) .di (st.regs .cx)) (st.ip+2) =
        SectorLisp.X86.setIp (SectorLisp.X86.setReg (SectorLisp.X86.setReg st .di (st.regs .cx)) .cx (st.regs .di)) (st.ip+2)
      rw [same]
  | first => rfl
  | second => rfl

theorem fullImageCons_allocation_pair_action (kind : FullImageConsAllocationPairKind)
    (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.instruction st st.memory
      (kind.beats st) (kind.arch st) (kind.world st) := by
  cases kind with
  | xchg =>
      exact ExecutionData.Action.transfer _ _ _ _ _ _
        (TransferBus.Action.xchg .word st (.reg .cx) (.reg .di) (st.regs .cx) (st.regs .di)
          st.memory st.memory st.memory st.memory st.memory [] [] [] []
          (SectorLisp.X86.setReg st .cx (st.regs .di))
          (SectorLisp.X86.setReg (SectorLisp.X86.setReg st .cx (st.regs .di)) .di (st.regs .cx)) trivial
          (OperandBus.Read.wordRegister .cx st.memory) (OperandBus.Read.wordRegister .di st.memory)
          (OperandBus.Write.wordRegister .cx (st.regs .di) st.memory) (OperandBus.Write.wordRegister .di (st.regs .cx) st.memory))
  | first => exact fullImageCons_store_action false profiles st
  | second => exact fullImageCons_store_action true profiles st

def fullImageConsAllocationPairData (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeTwoConsumed queued before.bus.machine (BitVec.ofNat 16 (target+24+kind.offset)) }
    before.bus.machine.arch.memory []
def fullImageConsAllocationPairWritten (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageConsAllocationPairData kind queued target before).bus
    (kind.world before.bus.machine.arch),kind.world before.bus.machine.arch⟩
def fullImageConsAllocationPairRetired (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.instruction before.bus.machine (fullImageConsAllocationPairWritten kind queued target before)
    (kind.arch before.bus.machine.arch)
def fullImageConsAllocationPairReturned (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageConsAllocationPairRetired kind queued target profiles before) before.inputs

/-- Actual operand epochs and compiler-derived parse are joined into ONE
instruction event; the store result is produced by actual RAM cycles. -/
theorem fullCompile_cons_allocation_pair_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageConsAllocationPairKind) (queued : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (queue : before.bus.machine.prefetch.bytes = if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+24+kind.offset)+(if queued then 1 else 0))
    (owner : before.bus.machine.busOwner = .cpu) (queuedOdd : queued = true → (target+24+kind.offset)%2 = 1)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeTwoEvents queued before.bus.machine (BitVec.ofNat 16 (target+24+kind.offset)) kind.opcode)
        (fullImageGcReadEpochEvents (kind.beats before.bus.machine.arch)) (kind.beats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageConsAllocationPairReturned kind queued target profiles before)) := by
  let parsed := fullCompile_cons_allocation_pair_parsed kind queued compiled code cs found queue next owner queuedOdd
  have dataArch : (fullImageConsAllocationPairData kind queued target before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageConsAllocationPairData fullImageNativeTwoConsumed
    split <;> rfl
  have dataCoherent : (fullImageConsAllocationPairData kind queued target before).world =
      (fullImageConsAllocationPairData kind queued target before).bus.machine.arch.memory := by
    rw [dataArch];rfl
  have dataOwner : (fullImageConsAllocationPairData kind queued target before).bus.machine.busOwner = .cpu := by
    unfold fullImageConsAllocationPairData fullImageNativeTwoConsumed
    split <;> exact owner
  have dataGrant : BusControl.grantDecision (fullImageConsAllocationPairData kind queued target before).bus before.inputs.hold = none := by
    unfold fullImageConsAllocationPairData fullImageNativeTwoConsumed
    split <;> simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageConsAllocationPairData kind queued target before) before.inputs
      (fullImageGcReadEpochEvents (kind.beats before.bus.machine.arch)) (kind.beats before.bus.machine.arch)
      (fullImageConsAllocationPairWritten kind queued target before) before.inputs := by
    cases kind with
    | xchg =>
        have same : fullImageConsAllocationPairWritten .xchg queued target before = fullImageConsAllocationPairData .xchg queued target before := by
          unfold fullImageConsAllocationPairWritten fullImageConsAllocationPairData fullImageNativeTwoConsumed
          split <;> rfl
        rw [same];exact EpochInput.Steps.refl _ _ noReset
    | first =>
        have actual := fullImageCons_store_epoch false (before := fullImageConsAllocationPairData .first queued target before)
          rfl noReset dataOwner idle dataGrant dataCoherent
        rw [dataArch] at actual;exact actual
    | second =>
        have actual := fullImageCons_store_epoch true (before := fullImageConsAllocationPairData .second queued target before)
          rfl noReset dataOwner idle dataGrant dataCoherent
        rw [dataArch] at actual;exact actual
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (kind.beats before.bus.machine.arch)) (kind.beats before.bus.machine.arch)
      (fullImageConsAllocationPairRetired kind queued target profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle noAcknowledge none _
      (fullImageConsAllocationPairWritten kind queued target before) (kind.arch before.bus.machine.arch) rfl history
      (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.instruction
          (fullImageConsAllocationPairData kind queued target before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageCons_allocation_pair_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩;rw [running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageConsAllocationPairRetired kind queued target profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullCompile_cons_allocation_pair_returned_core {text : String} {image : Image} {target : Nat}
    (kind : FullImageConsAllocationPairKind) (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+24+kind.offset)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch := by
  have actual : (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch = kind.arch before.bus.machine.arch := by
    exact Retirement.finish_keeps_actual_arch kind.instruction before.bus.machine
      { (fullImageConsAllocationPairWritten kind queued target before).bus.machine with arch := kind.arch before.bus.machine.arch }
      .completed profiles.trapSampling
  rw [actual,fullImageCons_allocation_pair_arch]
  have loaded := (fullCompile_cons_allocation_code compiled code found).2
  cases kind with
  | xchg => exact nativeCons_allocationXchg_step loaded cs entry
  | first => exact nativeCons_allocationFirstStore_step loaded cs entry
  | second => exact nativeCons_allocationSecondStore_step loaded cs entry

end SlispCompiler.Correctness
