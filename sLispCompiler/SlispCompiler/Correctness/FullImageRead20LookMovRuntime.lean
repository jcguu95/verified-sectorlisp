import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageApplyDispatchAction
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
/- Actual MOV AL,DL parsing/event/CPU/control source, preserves true RAM and scheduler; AL now carries pending DL. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def fullImageRead20LookMovDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .mov .byte (.reg .al) (.operand (.reg .dl))
  formValid := by decide
  length := 2
  remaining := [] }

theorem fullImage_read20_look_mov_decode : decode [0x88,0xd0]=.ok fullImageRead20LookMovDecoded := rfl

def fullImageRead20LookMovConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageRead20LookMovEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0x88 (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageRead20LookMovBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x88 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0xd0

theorem fullImage_read20_look_mov_read (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead20LookMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x88] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageRead20LookMovEvents queued machine site) [0x88,0xd0]
      (fullImageRead20LookMovConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0xd0 at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageRead20LookMovEvents,fullImageRead20LookMovConsumed,Bool.false_eq_true,ite_false]
    by_cases even : site%2=0
    · simp only [even,ite_true]
      have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=true := by
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site)=true
        rw [fullImageCode_alignment machine site fixed (by omega)];simp [even]
      simpa only [low,high] using fullImage_fresh_two_read true machine (BitVec.ofNat 16 site) queue next owner aligned
    · simp only [even,ite_false]
      have parity : site%2=1 := by omega
      have odd : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))).aligned=false := by
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 site)=false
        rw [fullImageCode_alignment machine site fixed (by omega)];simp [parity]
      have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) ((BitVec.ofNat 16 site : Word)+1))).aligned=true := by
        rw [cursor1]
        change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
        rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
      simpa only [fullImageFreshOddPairByte,cursor1,byte0,low1] using fullImage_fresh_odd_pair_read machine (BitVec.ofNat 16 site) queue next owner odd aligned
  · simp only [ite_true] at queue next
    simp only [fullImageRead20LookMovEvents,fullImageRead20LookMovConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageRead20LookMovParsed (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead20LookMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x88] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRead20LookMovConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageRead20LookMovEvents queued machine site
  bytes := [0x88,0xd0], decoded := fullImageRead20LookMovDecoded
  actualParse := fullImage_read20_look_mov_decode
  exhausted := rfl
  read := fullImage_read20_look_mov_read queued machine site bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_decode

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_read
/- Actual MOV AL,DL parsing/event/CPU/control source, preserves true RAM and scheduler; AL now carries pending DL. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def fullImageRead20LookMovArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.moveByte (.reg .al) (.location (.reg .dl)) ) 2 before

theorem fullImage_read20_look_mov_arch (before : ArchitecturalState) :
    fullImageRead20LookMovArch before=SectorLisp.X86.RuntimeCore.execute false (.moveByte (.reg .al) (.location (.reg .dl)) ) 2 before := rfl

theorem fullImage_read20_look_mov_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead20LookMovDecoded).instruction
      before before.memory [] (fullImageRead20LookMovArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .byte before (.reg .al) (.operand (.reg .dl))
      (SectorLisp.X86.readByteReg before .dl) before.memory before.memory before.memory [] []
      (SectorLisp.X86.writeByteReg before .al (SectorLisp.X86.readByteReg before .dl)) trivial
      (TransferBus.SourceRead.operand (.reg .dl : Operand .byte) (SectorLisp.X86.readByteReg before .dl)
        before.memory before.memory [] (OperandBus.Read.byteRegister .dl before.memory))
      (OperandBus.Write.byteRegister .al (SectorLisp.X86.readByteReg before .dl) before.memory))


def fullImageRead20LookMovData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRead20LookMovConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageRead20LookMovRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageRead20LookMovDecoded).instruction before.bus.machine
    (fullImageRead20LookMovData queued site before)
    (fullImageRead20LookMovArch before.bus.machine.arch)

def fullImageRead20LookMovReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead20LookMovRetired queued profiles site before) before.inputs

theorem fullImage_read20_look_mov_event_step (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageRead20LookMovBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x88] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead20LookMovEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageRead20LookMovReturned queued profiles site before)) := by
  let parsed := fullImageRead20LookMovParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageRead20LookMovData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageRead20LookMovData,fullImageRead20LookMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageRead20LookMovRetired queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageRead20LookMovData queued site before)
      (fullImageRead20LookMovArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead20LookMovDecoded).instruction
          (fullImageRead20LookMovData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_read20_look_mov_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageRead20LookMovRetired queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_arch

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_action

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_event_step
/- Actual MOV AL,DL parsing/event/CPU/control source, preserves true RAM and scheduler; AL now carries pending DL. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_read20_look_mov_core_decode (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0x88,0xd0]++suffix)=
      some (.base (.moveByte (.reg .al) (.location (.reg .dl))),2) := rfl

theorem fullImage_read20_look_mov_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch=fullImageRead20LookMovArch before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20LookMovReturned,fullImageRead20LookMovRetired,fullImageRead20LookMovData,fullImageRead20LookMovConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_read20_look_mov_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageRead20LookMovBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch := by
  rw [fullImage_read20_look_mov_returned_arch,fullImage_read20_look_mov_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x88,0xd0] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_read20_look_mov_core_decode ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base (.moveByte (.reg .al) (.location (.reg .dl))),2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_core_decode

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_arch

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_core
/- Actual MOV AL,DL parsing/event/CPU/control source, preserves true RAM and scheduler; AL now carries pending DL. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_read20_look_mov_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch = fullImageRead20LookMovArch before.bus.machine.arch ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.prefetch = (fullImageRead20LookMovConsumed queued before.bus.machine site).prefetch ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch.regs = (SectorLisp.X86.writeByteReg before.bus.machine.arch .al (SectorLisp.X86.readByteReg before.bus.machine.arch .dl)).regs ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageRead20LookMovReturned queued profiles site before).world = before.bus.machine.arch.memory ∧
    (fullImageRead20LookMovReturned queued profiles site before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20LookMovReturned,fullImageRead20LookMovRetired,fullImageRead20LookMovData,fullImageRead20LookMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_look_mov_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.mode = .running ∧
    (fullImageRead20LookMovReturned queued profiles site before).previousReset = before.previousReset ∧
    (fullImageRead20LookMovReturned queued profiles site before).phase = before.phase ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.locked = false ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20LookMovReturned,fullImageRead20LookMovRetired,fullImageRead20LookMovData,fullImageRead20LookMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_look_mov_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead20LookMovReturned queued profiles site before).bus.machine.arch.flags
      (fullImageRead20LookMovReturned queued profiles site before).bus.machine.pending
      (fullImageRead20LookMovReturned queued profiles site before).bus.machine.recognition
      (fullImageRead20LookMovReturned queued profiles site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20LookMovReturned,fullImageRead20LookMovRetired,fullImageRead20LookMovData,fullImageRead20LookMovConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageRead20LookMovDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead20LookMovArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.setReg,SectorLisp.X86.byteMoveData,SectorLisp.X86.writeByteLocation,SectorLisp.X86.writeByteReg,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read20_look_mov_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead20LookMovReturned queued profiles site before).bus
      (fullImageRead20LookMovReturned queued profiles site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20LookMovReturned,fullImageRead20LookMovRetired,fullImageRead20LookMovData,fullImageRead20LookMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead20LookMovDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_read20_look_mov_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead20LookMovReturned queued profiles site before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_read20_look_mov_returned_frame profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read20_look_mov_returned_control profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_read20_look_mov_returned_noGrant profiles queued site before pre.unlocked pre.noGrant,
    fullImage_read20_look_mov_returned_decision profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_frame

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_control

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_decision

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_noGrant

#print axioms SlispCompiler.Correctness.fullImage_read20_look_mov_returned_ready
