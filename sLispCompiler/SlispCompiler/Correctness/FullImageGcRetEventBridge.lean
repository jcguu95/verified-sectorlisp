import SlispCompiler.Correctness.FullImageGcPopEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcRetDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .returnNear 0
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageGcRetConsumed (machine : Machine) : Machine :=
  { machine with prefetch := { bytes := [0xce], nextOffset := 470 }, queueOperation := .firstByte }

def fullCompile_gc_ret_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 468)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcRetConsumed machine)
      machine.arch.memory machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 465) (by decide) (by decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 468) = 0xc3 := by
    simpa [show SectorLisp.X86.binaryByte 468 = 195 by rfl] using loaded 3 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 469) = 0xce := by
    simpa [show SectorLisp.X86.binaryByte 469 = 206 by rfl] using loaded 4 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 468) = 0xcec3 := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 468+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 469 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  let fetched := PrefetchBus.appendWord OperandBus.ramPlatform machine machine.arch.memory 0xcec3
  have fetch : PrefetchBus.Fetch OperandBus.ramPlatform machine machine.arch.memory
      [.readAlignedWord (.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 468)) 0xcec3]
      fetched machine.arch.memory := by
    have response := BusAccess.RamStep.readWord machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 468)
    rw [word] at response
    simpa only [PrefetchBus.target,next] using
      (PrefetchBus.Fetch.word (platform := OperandBus.ramPlatform) machine machine.arch.memory
        machine.arch.memory 0xcec3 owner
        (by simp [PrefetchBus.target,next,BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
          (fullCompile_loaderCertificate compiled).addresses.executionSegment])
        (by simp [fresh])
        (by simpa only [PrefetchBus.target,next,OperandBus.ramPlatform,BusAccess.ramInterface] using response))
  have consumed : Prefetch.consume fetched [0xce] .firstByte = fullImageGcRetConsumed machine := by
    simp [fetched,PrefetchBus.appendWord,Prefetch.consume,OperandBus.refresh,OperandBus.ramPlatform,
      fullImageGcRetConsumed,fresh,next]
  refine {
    events := [.bus (.readAlignedWord (.memory (SectorLisp.X86.physical
      (machine.arch.segments .cs) 468)) 0xcec3),.consumed true 0xc3]
    bytes := [0xc3]
    decoded := fullImageGcRetDecoded
    actualParse := rfl
    exhausted := rfl
    read := ?_ }
  rw [← consumed]
  exact PrefetchBus.ReadBytes.fetch true machine fetched _ machine.arch.memory machine.arch.memory
    machine.arch.memory _ _ _ fetch
    (PrefetchBus.ReadBytes.consume true fetched _ _ _ 0xc3 [0xce] [] []
      (by simp [fetched,PrefetchBus.appendWord,fresh,BusAccess.lowByte,BusAccess.highByte])
      (PrefetchBus.ReadBytes.done false _ _))

def fullImageGcRetArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute .ret 1 before

theorem fullImageGc_ret_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageGcRetDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageGcRetArch before) before.memory := by
  let popped := StackBus.afterPop OperandBus.ramPlatform before before.memory
  have pop : StackBus.PopWord OperandBus.ramPlatform before before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) popped before.memory :=
    StackBus.PopWord.bus before before.memory before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) rfl (fullImageGcStack_readWord before)
  have data := ReturnBus.Action.near before popped before.memory before.memory
    (fullImageGcStackWord before) 0 (fullImageGcStackReadBeats before) pop
  simpa (config := { contextual := true }) [fullImageGcRetDecoded,fullImageGcRetArch,popped,StackBus.afterPop,OperandBus.refresh,
    OperandBus.ramPlatform,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    SectorLisp.X86.loadWord,fullImageGcStackWord,fullImageGcStackAddress] using
    (ExecutionData.Action.returnFromCall (profiles := profiles) (selected := none) (length := 1)
      _ _ _ _ _ _ data)

def fullImageGcRetData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcRetConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcRetRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcRetDecoded.instruction before.bus.machine
    (fullImageGcRetData before) (fullImageGcRetArch before.bus.machine.arch)

def fullImageGcRetReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcRetRetired profiles before) before.inputs

/-- The fresh queue is produced by the preceding POP. RET fetches its real
word, reads the actual stack return address, retires and flushes the queue. -/
theorem fullCompile_gc_ret_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 468)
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
          (before.bus.machine.arch.segments .cs) 468)) 0xcec3),.consumed true 0xc3]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcRetReturned profiles before)) := by
  let parsed := fullCompile_gc_ret_parsed compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImageGcRetData before).bus before.inputs.hold = none := by
    simpa [fullImageGcRetData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcRetConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageGcRetData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageGcRetRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcRetData before)
      (fullImageGcRetArch before.bus.machine.arch) rfl history
      (fullImageGc_ret_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcRetRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_ret_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcRetReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcRetReturned profiles before).bus.machine.prefetch.nextOffset = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageGcRetReturned profiles before).bus.machine.arch.ip = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageGcRetReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageGcRetReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcRetReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcRetReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_ret_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 468) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcRetReturned profiles before).bus.machine.arch := by
  have loaded := (fullCompile_gcCall_originalWindow compiled runtime
    (offset := 465) (by decide) (by decide)).subwindow (skip := 3) (kept := 1) (by decide)
  exact fullImageGcOriginal_core_step loaded cs entry (by decide) (by decide)
    (by intro suffix; cases suffix <;> rfl)

end SlispCompiler.Correctness
