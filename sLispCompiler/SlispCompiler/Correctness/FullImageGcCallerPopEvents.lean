import SlispCompiler.Correctness.FullImageGcCallEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCallerPopDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .dx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageGcCallerPopConsumed (machine : Machine) : Machine :=
  { machine with prefetch := { bytes := [0x89], nextOffset := 450 }, queueOperation := .firstByte }

def fullCompile_gc_caller_pop_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 448)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcCallerPopConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 448) (by decide) (by decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 448) = 0x5a := by
    simpa [show SectorLisp.X86.binaryByte 448 = 90 by rfl] using loaded 0 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 449) = 0x89 := by
    simpa [show SectorLisp.X86.binaryByte 449 = 137 by rfl] using loaded 1 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 448) = 0x895a := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 448+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 449 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory 0x895a
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 448)) 0x895a]
      fetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 448)
    rw [word] at response
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory 0x895a owner
        (by simp [PrefetchBus.target,next,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment])
        (by simp [fresh])
        (by simpa only [PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have consumed : Prefetch.consume fetched [0x89] .firstByte = fullImageGcCallerPopConsumed machine := by
    simp [fetched,PrefetchBus.appendWord,Prefetch.consume,OperandBus.refresh,OperandBus.ramPlatform,
      fullImageGcCallerPopConsumed,fresh,next]
  refine {
    events := [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 448)) 0x895a),.consumed true 0x5a]
    bytes := [0x5a]
    decoded := fullImageGcCallerPopDecoded
    actualParse := rfl
    exhausted := rfl
    read := ?_ }
  rw [← consumed]
  exact PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
    machine.arch.memory _ _ _ fetch
    (PrefetchBus.ReadBytes.consume true fetched _ _ _ 0x5a [0x89] [] []
      (by simp [fetched,PrefetchBus.appendWord,fresh,BusAccess.lowByte,BusAccess.highByte])
      (PrefetchBus.ReadBytes.done false _ _))

def fullImageGcCallerPopArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .dx) 1 before

theorem fullImageGc_caller_pop_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageGcCallerPopDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageGcCallerPopArch before) before.memory := by
  exact fullImageGc_pop_action profiles before

def fullImageGcCallerPopData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcCallerPopConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcCallerPopRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcCallerPopDecoded.instruction before.bus.machine
    (fullImageGcCallerPopData before) (fullImageGcCallerPopArch before.bus.machine.arch)

def fullImageGcCallerPopReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcCallerPopRetired profiles before) before.inputs

/-- Natural raw448 entry fetches the actual POP/MOV word, retaining the
MOV opcode while POP reads the actual saved mark at SS:SP. -/
theorem fullCompile_gc_caller_pop_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 448)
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
      (.ordinary (.instruction
        [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical
          (before.bus.machine.arch.segments .cs) 448)) 0x895a),.consumed true 0x5a]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcCallerPopReturned profiles before)) := by
  let parsed := fullCompile_gc_caller_pop_parsed compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImageGcCallerPopData before).bus before.inputs.hold = none := by
    simpa [fullImageGcCallerPopData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcCallerPopConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageGcCallerPopData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageGcCallerPopRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcCallerPopData before)
      (fullImageGcCallerPopArch before.bus.machine.arch) rfl history
      (fullImageGc_caller_pop_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcCallerPopRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_caller_pop_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCallerPopReturned profiles before).bus.machine.prefetch.bytes = [0x89] ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.prefetch.nextOffset = 450 ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.arch.regs .dx = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageGcCallerPopReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_caller_pop_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 448) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcCallerPopReturned profiles before).bus.machine.arch := by
  exact fullImageGcOriginal_core_step
    (fullCompile_gcCall_originalWindow compiled runtime (offset := 448) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix; cases suffix <;> rfl)

end SlispCompiler.Correctness
