import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageApplyDispatchAction
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
/- Actual MOV DI,CX parsing/event/CPU/control source, preserves true RAM and scheduler; DI now carries heap scratch. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def fullImageRead9InitMovDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .di) (.operand (.reg .cx))
  formValid := by decide
  length := 2
  remaining := [] }

theorem fullImage_read9_init_mov_decode : decode [0x89,0xcf]=.ok fullImageRead9InitMovDecoded := rfl

def fullImageRead9InitMovConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageRead9InitMovEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0x89 (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageRead9InitMovBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x89 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0xcf

theorem fullImage_read9_init_mov_read (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead9InitMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x89] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageRead9InitMovEvents queued machine site) [0x89,0xcf]
      (fullImageRead9InitMovConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0xcf at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageRead9InitMovEvents,fullImageRead9InitMovConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageRead9InitMovEvents,fullImageRead9InitMovConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageRead9InitMovParsed (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead9InitMovBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x89] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRead9InitMovConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageRead9InitMovEvents queued machine site
  bytes := [0x89,0xcf], decoded := fullImageRead9InitMovDecoded
  actualParse := fullImage_read9_init_mov_decode
  exhausted := rfl
  read := fullImage_read9_init_mov_read queued machine site bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_decode

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_read
/- Actual MOV DI,CX parsing/event/CPU/control source, preserves true RAM and scheduler; DI now carries heap scratch. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def fullImageRead9InitMovArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.mov (.reg .di) (.reg .cx)))) ) 2 before

theorem fullImage_read9_init_mov_arch (before : ArchitecturalState) :
    fullImageRead9InitMovArch before=SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.mov (.reg .di) (.reg .cx)))) ) 2 before := rfl

theorem fullImage_read9_init_mov_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead9InitMovDecoded).instruction
      before before.memory [] (fullImageRead9InitMovArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word before (.reg .di) (.operand (.reg .cx))
      (before.regs .cx) before.memory before.memory before.memory [] []
      (SectorLisp.X86.setReg before .di (before.regs .cx)) trivial
      (TransferBus.SourceRead.operand (.reg .cx : Operand .word) (before.regs .cx) before.memory before.memory []
        (OperandBus.Read.wordRegister .cx before.memory))
      (OperandBus.Write.wordRegister .di (before.regs .cx) before.memory))


def fullImageRead9InitMovData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRead9InitMovConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageRead9InitMovRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageRead9InitMovDecoded).instruction before.bus.machine
    (fullImageRead9InitMovData queued site before)
    (fullImageRead9InitMovArch before.bus.machine.arch)

def fullImageRead9InitMovReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead9InitMovRetired queued profiles site before) before.inputs

theorem fullImage_read9_init_mov_event_step (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageRead9InitMovBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x89] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead9InitMovEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageRead9InitMovReturned queued profiles site before)) := by
  let parsed := fullImageRead9InitMovParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageRead9InitMovData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageRead9InitMovData,fullImageRead9InitMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageRead9InitMovRetired queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageRead9InitMovData queued site before)
      (fullImageRead9InitMovArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead9InitMovDecoded).instruction
          (fullImageRead9InitMovData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_read9_init_mov_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageRead9InitMovRetired queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_arch

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_action

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_event_step
/- Actual MOV DI,CX parsing/event/CPU/control source, preserves true RAM and scheduler; DI now carries heap scratch. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_read9_init_mov_core_decode (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0x89,0xcf]++suffix)=
      some (.base (.base (.base (.core (.mov (.reg .di) (.reg .cx))))),2) := rfl

theorem fullImage_read9_init_mov_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch=fullImageRead9InitMovArch before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead9InitMovReturned,fullImageRead9InitMovRetired,fullImageRead9InitMovData,fullImageRead9InitMovConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_read9_init_mov_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageRead9InitMovBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch := by
  rw [fullImage_read9_init_mov_returned_arch,fullImage_read9_init_mov_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x89,0xcf] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_read9_init_mov_core_decode ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base (.base (.base (.core (.mov (.reg .di) (.reg .cx))))),2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_core_decode

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_arch

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_core
/- Actual MOV DI,CX parsing/event/CPU/control source, preserves true RAM and scheduler; DI now carries heap scratch. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_read9_init_mov_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch = fullImageRead9InitMovArch before.bus.machine.arch ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.prefetch = (fullImageRead9InitMovConsumed queued before.bus.machine site).prefetch ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch.regs = (SectorLisp.X86.setReg before.bus.machine.arch .di (before.bus.machine.arch.regs .cx)).regs ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageRead9InitMovReturned queued profiles site before).world = before.bus.machine.arch.memory ∧
    (fullImageRead9InitMovReturned queued profiles site before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead9InitMovReturned,fullImageRead9InitMovRetired,fullImageRead9InitMovData,fullImageRead9InitMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read9_init_mov_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.mode = .running ∧
    (fullImageRead9InitMovReturned queued profiles site before).previousReset = before.previousReset ∧
    (fullImageRead9InitMovReturned queued profiles site before).phase = before.phase ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.locked = false ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead9InitMovReturned,fullImageRead9InitMovRetired,fullImageRead9InitMovData,fullImageRead9InitMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read9_init_mov_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead9InitMovReturned queued profiles site before).bus.machine.arch.flags
      (fullImageRead9InitMovReturned queued profiles site before).bus.machine.pending
      (fullImageRead9InitMovReturned queued profiles site before).bus.machine.recognition
      (fullImageRead9InitMovReturned queued profiles site before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead9InitMovReturned,fullImageRead9InitMovRetired,fullImageRead9InitMovData,fullImageRead9InitMovConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageRead9InitMovDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead9InitMovArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read9_init_mov_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead9InitMovReturned queued profiles site before).bus
      (fullImageRead9InitMovReturned queued profiles site before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead9InitMovReturned,fullImageRead9InitMovRetired,fullImageRead9InitMovData,fullImageRead9InitMovConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead9InitMovDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshTripleConsumed,fullImageFreshOddTripleConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Prefetch.consume,unlocked] using noGrant

theorem fullImage_read9_init_mov_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead9InitMovReturned queued profiles site before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_read9_init_mov_returned_frame profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read9_init_mov_returned_control profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_read9_init_mov_returned_noGrant profiles queued site before pre.unlocked pre.noGrant,
    fullImage_read9_init_mov_returned_decision profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_frame

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_control

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_decision

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_noGrant

#print axioms SlispCompiler.Correctness.fullImage_read9_init_mov_returned_ready
