import SlispCompiler.Correctness.FullImageGcRepQueuedBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCmpArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before
    (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
      (Arithmetic.aluFlags .byte .cmp (SectorLisp.X86.readByteReg before .al) 0
        before.flags false)) 2

/-- Uniform correspondence of the six CMP status flags. The range facts
come from the actual byte value, rather than a tested set of machine states. -/
theorem fullImageGc_cmp_flags (value : Byte) (old : Flags) :
    Arithmetic.aluFlags .byte .cmp value 0 old false =
      SectorLisp.X86.byteAluFlags .cmp value 0 old := by
  have bound := value.isLt
  have result : Arithmetic.carryResult .byte .sbb value 0 false = value := by
    apply BitVec.eq_of_toNat_eq
    simp [Arithmetic.carryResult,Arithmetic.carryResultNat,Arithmetic.modulus,
      Width.bits,BitVec.toNat_ofNat]
    omega
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [result]
  simp [Arithmetic.signedCarryTotal,Arithmetic.signedValue,Arithmetic.modulus,Width.bits,
    SectorLisp.X86.byteAluFlags,SectorLisp.X86.byteAluResult,
    Arithmetic.lowByteParity,SectorLisp.X86.evenByteParity]
  refine ⟨rfl,rfl,?_,?_⟩ <;>
    (by_cases small : value.toNat < 128 <;> simp [small] <;> omega)

theorem fullImageGc_cmp_arch (before : ArchitecturalState) :
    fullImageGcCmpArch before = SectorLisp.X86.execute
      (.aluByte .cmp .al (.immediate 0)) 2 before := by
  unfold fullImageGcCmpArch
  rw [fullImageGc_cmp_flags]
  rfl

/-- The actual register/immediate reads construct CMP's data action. There
are no operand bus beats and no assumed successful execution history. -/
theorem fullImageGc_cmp_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      fullImageGcCmpDecoded.instruction before before.memory []
      (fullImageGcCmpArch before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.compare .byte (.reg .al) (.immediate 0) before
      before.memory before.memory before.memory (SectorLisp.X86.readByteReg before .al) 0 [] []
      (OperandBus.Read.byteRegister .al before.memory)
      (ArithmeticBus.ReadSource.immediate 0 before.memory))

def fullImageGcCmpData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin
    { before.bus with machine := fullImageGcPairConsumed before.bus.machine 462 0xf300 }
    before.bus.machine.arch.memory []

def fullImageGcCmpRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcCmpDecoded.instruction before.bus.machine
    (fullImageGcCmpData before) (fullImageGcCmpArch before.bus.machine.arch)

def fullImageGcCmpReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcCmpRetired profiles before) before.inputs

/-- CMP consumes the actual queued opcode and aligned RAM word, executes
its data action, and retires with the retained F3. RESET and dispatcher
premises describe the incoming environment; no post-history is a premise. -/
theorem fullCompile_gc_cmp_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0x3c])
    (next : before.bus.machine.prefetch.nextOffset = 462)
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
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 462 0x3c 0xf300)
        [] [] before.inputs)) (.ordinary (fullImageGcCmpReturned profiles before)) := by
  let parsed := fullCompile_gc_cmp_rep_parsed compiled runtime cs queued next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageGcCmpRetired profiles before) before.inputs := by
    rw [platform, coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageGcCmpData before)
      (fullImageGcCmpArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageGcCmpData before) before.inputs noReset)
      (fullImageGc_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageGcCmpRetired profiles before) before.inputs canOperate boundary running decision epoch)

/-- Retirement keeps the actual next-instruction prefix and cursor, all
registers, segments and RAM. The direction flag is inherited by REP. -/
theorem fullImageGc_cmp_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCmpReturned profiles before).bus.machine.prefetch.bytes = [0xf3] ∧
    (fullImageGcCmpReturned profiles before).bus.machine.prefetch.nextOffset = 464 ∧
    (fullImageGcCmpReturned profiles before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageGcCmpReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcCmpReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcCmpReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 2 ∧
    (fullImageGcCmpReturned profiles before).bus.machine.arch.flags.direction =
      before.bus.machine.arch.flags.direction := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_cmp_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 461) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcCmpReturned profiles before).bus.machine.arch := by
  change SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
    (fullImageGcCmpArch before.bus.machine.arch)
  rw [fullImageGc_cmp_arch]
  exact fullImageGcOriginal_core_step
    (fullCompile_gcCall_originalWindow compiled runtime
      (offset := 461) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix; rfl)

/-- A quiet external environment and TF=0 imply the next dispatcher
decision after CMP. An old deferral window cannot justify this decision. -/
theorem fullImageGc_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary
      (fullImageGcCmpReturned profiles before).bus.machine.arch.flags
      (fullImageGcCmpReturned profiles before).bus.machine.pending
      (fullImageGcCmpReturned profiles before).bus.machine.recognition
      (fullImageGcCmpReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCmpReturned,InputControl.afterInstruction,fullImageGcCmpRetired,
      ExecutionPhases.retire,fullImageGcCmpData,ExecutionPhases.begin,
      fullImageGcPairConsumed,fullImageGcCmpDecoded,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
      Retirement.windowFor,ExecutionData.beginInstruction,fullImageGcCmpArch,
      ExecutionData.advance,ArithmeticBus.flagged,OperandBus.refresh,
      Arithmetic.aluFlags,Arithmetic.carryFlags,InterruptControl.chooseBoundary,
      SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImageGc_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCmpReturned profiles before).bus
      (fullImageGcCmpReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCmpReturned,InputControl.afterInstruction,
    fullImageGcCmpRetired,ExecutionPhases.retire,fullImageGcCmpDecoded,
    Retirement.finishData,Retirement.needsQueueReset,fullImageGcCmpData,
    ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,unlocked]
    using noGrant

/-- The actual CMP/REP pair executes in the general event model without
discarding its prefetched F3. Both architectural steps and the final RAM
projection are tied to the same constructed execution. -/
theorem fullCompile_gc_cmp_rep_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 461)
    (queued : before.bus.machine.prefetch.bytes = [0x3c])
    (next : before.bus.machine.prefetch.nextOffset = 462)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (forward : before.bus.machine.arch.flags.direction = false) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary out) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch out.bus.machine.arch ∧
      out.bus.machine.arch = SectorLisp.X86.execute .repMovsb 2
        (SectorLisp.X86.execute (.aluByte .cmp .al (.immediate 0)) 2 before.bus.machine.arch) ∧
      out.world = (SectorLisp.X86.execute .repMovsb 2
        (SectorLisp.X86.execute (.aluByte .cmp .al (.immediate 0)) 2 before.bus.machine.arch)).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch.bytes = [0x89] ∧
      out.bus.machine.prefetch.nextOffset = 466 ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary := by
  let middle := fullImageGcCmpReturned profiles before
  have cmpStep := fullCompile_gc_cmp_event_step profiles haltProfile waitProfile compiled runtime cs
    queued next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have middleEntry : middle.bus.machine.arch.ip = 463 := by
    change before.bus.machine.arch.ip + 2 = 463
    rw [entry]
    rfl
  have middleDecision := fullImageGc_cmp_returned_decision profiles before noNmi noIntr noTrap
  have middleGrant := fullImageGc_cmp_returned_noGrant profiles before unlocked noGrant
  obtain ⟨out,events,trace,core,arch,world,inputs,prefetch,cursor,outIdle,outAck,outBoundary⟩ :=
    fullCompile_gc_rep_queued_event_execution (before := middle) profiles haltProfile waitProfile
      compiled runtime cs middleEntry rfl rfl owner platform rfl rfl noReset previousReset
      boundary idle noAcknowledge middleDecision middleGrant forward
  have cmpCore := fullCompile_gc_cmp_returned_core profiles before compiled runtime cs entry
  have both : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch out.bus.machine.arch :=
    SectorLisp.X86.ArchitectureCore.Steps.succ cmpCore
      (SectorLisp.X86.ArchitectureCore.Steps.succ core
        (SectorLisp.X86.ArchitectureCore.Steps.zero _))
  change out.bus.machine.arch = SectorLisp.X86.execute .repMovsb 2
    (fullImageGcCmpArch before.bus.machine.arch) at arch
  change out.world = (SectorLisp.X86.execute .repMovsb 2
    (fullImageGcCmpArch before.bus.machine.arch)).memory at world
  rw [fullImageGc_cmp_arch] at arch world
  exact ⟨out,_,RunControl.Steps.next cmpStep trace,both,arch,world,inputs,prefetch,
    cursor,outIdle,outAck,outBoundary⟩

end SlispCompiler.Correctness
