import SlispCompiler.Correctness.FullImageConsLeaParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageConsLeaArch (before : ArchitecturalState) : ArchitecturalState := consTail246After before

theorem fullImage_cons_lea_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageConsLeaDecoded.instruction
      before before.memory [] (fullImageConsLeaArch before) before.memory := by
  simpa [fullImageConsLeaDecoded,fullImageConsLeaArch,consTail246After,consTail246Instruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
    SectorLisp.X86.execute,SectorLisp.X86.effectiveOffset,effectiveOffset,ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.setIp,SectorLisp.X86.setReg,BitVec.add_zero] using
    (ExecutionData.Action.transfer (platform := OperandBus.ramPlatform) (profiles := profiles) (selected := none) (length := 3)
      _ _ _ _ _ _ (TransferBus.Action.lea before .cx ⟨.di,4,.byte⟩ before.memory))

def fullImageConsLeaData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageConsLeaConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageConsLeaRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageConsLeaDecoded.instruction before.bus.machine
    (fullImageConsLeaData before) (fullImageConsLeaArch before.bus.machine.arch)

def fullImageConsLeaReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageConsLeaRetired profiles before) before.inputs

theorem fullCompile_cons_lea_event_step
    {text : String} {image : Image} {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 246)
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
      (.ordinary (.instruction (fullImageConsLeaEvents before.bus.machine) [] [] before.inputs))
      (.ordinary (fullImageConsLeaReturned profiles before)) := by
  let parsed := fullCompile_cons_lea_fresh_parsed compiled runtime cs fresh next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageConsLeaRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageConsLeaData before)
      (fullImageConsLeaArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageConsLeaData before) before.inputs noReset)
      (fullImage_cons_lea_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageConsLeaRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullCompile_cons_lea_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 246) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageConsLeaReturned profiles before).bus.machine.arch := by
  exact fullCompile_consTail_step_246 compiled runtime cs entry

end SlispCompiler.Correctness
