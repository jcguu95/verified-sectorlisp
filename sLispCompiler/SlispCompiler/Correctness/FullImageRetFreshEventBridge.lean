import SlispCompiler.Correctness.FullImageGcMoveFreshExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageRam_read16_lowByte (memory : Memory) (address : Address) :
    BusAccess.lowByte (SectorLisp.X86.read16 memory address) = memory address := by
  have lowBound := (memory address).isLt
  have highBound := (memory (address+1)).isLt
  apply BitVec.eq_of_toNat_eq
  simp [BusAccess.lowByte,SectorLisp.X86.read16,BitVec.toNat_ofNat]
  omega

def fullImageRetCodeAddress (machine : Machine) : Address :=
  SectorLisp.X86.physical (machine.arch.segments .cs) machine.prefetch.nextOffset

def fullImageRetCodeWord (machine : Machine) : Word :=
  SectorLisp.X86.read16 machine.arch.memory (fullImageRetCodeAddress machine)

def fullImageRetCodeBeat (machine : Machine) : BusAccess.Beat :=
  if (PrefetchBus.target machine).aligned then
    .readAlignedWord (PrefetchBus.target machine) (fullImageRetCodeWord machine)
  else .readByte (PrefetchBus.target machine) (machine.arch.memory (fullImageRetCodeAddress machine))

def fullImageRetFreshConsumed (machine : Machine) : Machine :=
  { machine with
    prefetch := {
      bytes := if (PrefetchBus.target machine).aligned then [BusAccess.highByte (fullImageRetCodeWord machine)] else []
      nextOffset := machine.prefetch.nextOffset + (if (PrefetchBus.target machine).aligned then 2 else 1) }
    queueOperation := .firstByte }

def fullImageRetFreshEvents (machine : Machine) : List PrefetchBus.Event :=
  [.bus (fullImageRetCodeBeat machine),.consumed true 0xc3]

/-- A uniform near RET entry, for aligned word or initial odd-byte code
fetches. Only its actual opcode is a premise; the stack word is read from RAM. -/
theorem fullImage_ret_fresh_read (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0xc3)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageRetFreshEvents machine) [0xc3] (fullImageRetFreshConsumed machine) machine.arch.memory := by
  have low : BusAccess.lowByte (fullImageRetCodeWord machine) = 0xc3 :=
    (fullImageRam_read16_lowByte _ _).trans opcode
  by_cases aligned : (PrefetchBus.target machine).aligned = true
  · let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory
      (fullImageRetCodeWord machine)
    have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
        [.readAlignedWord (PrefetchBus.target machine) (fullImageRetCodeWord machine)]
        fetched machine.arch.memory :=
      PrefetchBus.Fetch.word machine machine.arch.memory machine.arch.memory
        (fullImageRetCodeWord machine) owner aligned (by simp [fresh])
        (BusAccess.RamStep.readWord _ _)
    have consumed : Prefetch.consume fetched [BusAccess.highByte (fullImageRetCodeWord machine)] .firstByte =
        fullImageRetFreshConsumed machine := by
      simp [fetched,PrefetchBus.appendWord,Prefetch.consume,fullImageRetFreshConsumed,
        OperandBus.refresh,OperandBus.ramPlatform,fresh,aligned]
    rw [← consumed]
    simpa only [fullImageRetFreshEvents,fullImageRetCodeBeat,aligned,ite_true,PrefetchBus.consumeOperation,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using
      (PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
        machine.arch.memory _ _ _ fetch
        (PrefetchBus.ReadBytes.consume true fetched _ _ _ 0xc3 [BusAccess.highByte (fullImageRetCodeWord machine)]
          [] [] (by simp [fetched,PrefetchBus.appendWord,fresh,low])
          (PrefetchBus.ReadBytes.done false _ _)))
  · have odd : (PrefetchBus.target machine).aligned = false := Bool.eq_false_iff.mpr aligned
    let fetched := PrefetchBus.appendOddByte OperandBus.ramPlatform machine machine.arch.memory 0xc3
    have response : BusAccess.RamStep machine.arch.memory (.readByte (PrefetchBus.target machine) 0xc3)
        machine.arch.memory := by
      have actual := BusAccess.RamStep.readByte machine.arch.memory (fullImageRetCodeAddress machine)
      rw [opcode] at actual
      exact actual
    have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
        [.readByte (PrefetchBus.target machine) 0xc3] fetched machine.arch.memory :=
      PrefetchBus.Fetch.initialOdd machine machine.arch.memory machine.arch.memory 0xc3 owner odd fresh response
    have consumed : Prefetch.consume fetched [] .firstByte = fullImageRetFreshConsumed machine := by
      simp [fetched,PrefetchBus.appendOddByte,Prefetch.consume,fullImageRetFreshConsumed,
        OperandBus.refresh,OperandBus.ramPlatform,fresh,odd]
    rw [← consumed]
    simpa only [fullImageRetFreshEvents,fullImageRetCodeBeat,odd,ite_false,opcode,PrefetchBus.consumeOperation,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,ite_true,Bool.false_eq_true] using
      (PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
        machine.arch.memory _ _ _ fetch
        (PrefetchBus.ReadBytes.consume true fetched _ _ _ 0xc3 [] [] []
          (by simp [fetched,PrefetchBus.appendOddByte,fresh]) (PrefetchBus.ReadBytes.done false _ _)))

def fullImage_ret_fresh_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0xc3)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageRetFreshEvents machine
  bytes := [0xc3]
  decoded := fullImageGcRetDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_ret_fresh_read machine fresh opcode owner }

def fullImageRetFreshData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRetFreshConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageRetFreshRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcRetDecoded.instruction before.bus.machine
    (fullImageRetFreshData before) (fullImageGcRetArch before.bus.machine.arch)

def fullImageRetFreshReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRetFreshRetired profiles before) before.inputs

/-- Actual RET retirement erases the fetched suffix in both alignment cases.
Its complete returned state agrees with the previously proved stack frame. -/
theorem fullImageRetFreshReturned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    fullImageRetFreshReturned profiles before = fullImageGcRetReturned profiles before := rfl

theorem fullImage_ret_fresh_event_step {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0xc3)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRetFreshEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageRetFreshReturned profiles before)) := by
  let parsed := fullImage_ret_fresh_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageRetFreshData before).bus before.inputs.hold = none := by
    simpa [fullImageRetFreshData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageRetFreshConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageRetFreshData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageRetFreshRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageRetFreshData before)
      (fullImageGcRetArch before.bus.machine.arch) rfl history
      (fullImageGc_ret_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageRetFreshRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_ret_fresh_returned_core (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0xc3) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageRetFreshReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0xc3 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch =
      195 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    have zero : before.bus.machine.arch.ip + 0 = before.bus.machine.arch.ip :=
      BitVec.add_zero _
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical
      (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = 195 :: _
    rw [zero,byte]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core .ret))),1) := by
    rw [fetched]
    rfl
  exact ⟨.base (.base (.base (.core .ret))),1,decoded,
    .base false (.base (.base (.core .ret))) 1 before.bus.machine.arch⟩

end SlispCompiler.Correctness
