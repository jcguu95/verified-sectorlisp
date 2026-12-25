import SlispCompiler.Correctness.FullImageConsHeapTailParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageConsHeapTailArch (kind : FullImageConsHeapTailKind) (st : ArchitecturalState) : ArchitecturalState :=
  match kind with
  | .branch => ControlFlow.conditionalData st .a 3 2
  | .skip => SectorLisp.X86.setIp st (st.ip+3+3)

theorem fullImageCons_heap_tail_arch (kind : FullImageConsHeapTailKind) (st : ArchitecturalState) :
    fullImageConsHeapTailArch kind st = SectorLisp.X86.RuntimeCore.execute false kind.coreInstruction kind.length st := by
  cases kind with
  | branch =>
      change ControlFlow.conditionalData st .a 3 2 = SectorLisp.X86.execute (.branch .above (SectorLisp.X86.signedByte 3)) 2 st
      cases carry : st.flags.carry <;> cases zero : st.flags.zero <;> simp [carry,zero,SectorLisp.X86.setIp,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
        ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,
        SectorLisp.X86.signedByte]
  | skip => rfl

theorem fullImageCons_heap_tail_action (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none kind.length kind.instruction st st.memory []
      (fullImageConsHeapTailArch kind st) st.memory := by
  cases kind with
  | branch => exact ExecutionData.Action.conditional .a 3 st st.memory
  | skip => exact ExecutionData.Action.jump _ _ _ _ _ _ (JumpBus.Action.nearRelative st st.memory 3)

def fullImageConsHeapTailData (kind : FullImageConsHeapTailKind) (target : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageConsHeapTailConsumed kind before.bus.machine target }
    before.bus.machine.arch.memory []

def fullImageConsHeapTailRetired (kind : FullImageConsHeapTailKind) (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.instruction before.bus.machine (fullImageConsHeapTailData kind target before)
    (fullImageConsHeapTailArch kind before.bus.machine.arch)

def fullImageConsHeapTailReturned (kind : FullImageConsHeapTailKind) (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageConsHeapTailRetired kind profiles target before) before.inputs

theorem fullCompile_cons_heap_tail_event_step {text : String} {image : Image} {target start : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageConsHeapTailKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (queue : before.bus.machine.prefetch.bytes = if start % 2 = 0 then [] else [kind.opcode])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (start+kind.offset+(if start % 2 = 0 then 0 else 1)))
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
      (.ordinary (.instruction (fullImageConsHeapTailFetchEvents kind before.bus.machine start) [] [] before.inputs))
      (.ordinary (fullImageConsHeapTailReturned kind profiles start before)) := by
  let parsed := fullCompile_cons_heap_tail_parsed kind compiled code cs found location queue next owner
  have dataArch : (fullImageConsHeapTailData kind start before).bus.machine.arch = before.bus.machine.arch := by
    cases kind <;> simp only [fullImageConsHeapTailData,fullImageConsHeapTailConsumed] <;> split <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageConsHeapTailRetired kind profiles start before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle
      noAcknowledge none [] (fullImageConsHeapTailData kind start before) (fullImageConsHeapTailArch kind before.bus.machine.arch)
      rfl (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none kind.length kind.instruction
          (fullImageConsHeapTailData kind start before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageCons_heap_tail_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageConsHeapTailRetired kind profiles start before) before.inputs canOperate boundary running decision epoch)

end SlispCompiler.Correctness
