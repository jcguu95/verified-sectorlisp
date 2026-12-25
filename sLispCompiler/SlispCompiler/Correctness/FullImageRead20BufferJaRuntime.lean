import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageApplyDispatchAction
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
/- Actual JA +3 parsing/event/CPU/control source, preserves true RAM and scheduler; condition uses the actual DI/buffer comparison. Aided by Muse Spark and Codex. -/

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def fullImageRead20BufferJaDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .conditionalJump .a 3
  formValid := by decide
  length := 2
  remaining := [] }

theorem fullImage_read20_buffer_ja_decode : decode [0x77,0x03]=.ok fullImageRead20BufferJaDecoded := rfl

def fullImageRead20BufferJaConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageRead20BufferJaEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0x77 (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageRead20BufferJaBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x77 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0x03

theorem fullImage_read20_buffer_ja_read (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead20BufferJaBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x77] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageRead20BufferJaEvents queued machine site) [0x77,0x03]
      (fullImageRead20BufferJaConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0x03 at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageRead20BufferJaEvents,fullImageRead20BufferJaConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageRead20BufferJaEvents,fullImageRead20BufferJaConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageRead20BufferJaParsed (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead20BufferJaBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x77] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRead20BufferJaConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageRead20BufferJaEvents queued machine site
  bytes := [0x77,0x03], decoded := fullImageRead20BufferJaDecoded
  actualParse := fullImage_read20_buffer_ja_decode
  exhausted := rfl
  read := fullImage_read20_buffer_ja_read queued machine site bytes fixed bound queue next oddQueued owner }


def fullImageRead20BufferJaArch (before : ArchitecturalState) : ArchitecturalState :=
  ControlFlow.conditionalData before .a 3 2

theorem fullImage_read20_buffer_ja_arch (before : ArchitecturalState) :
    fullImageRead20BufferJaArch before=SectorLisp.X86.RuntimeCore.execute false
      (.base (.base (.core (.branch .above 3)))) 2 before := by
  cases carry : before.flags.carry <;> cases zero : before.flags.zero
  all_goals simp [fullImageRead20BufferJaArch,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,
    ControlFlow.nextIP,ControlFlow.signedDisplacement,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,
    SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,carry,zero]

theorem fullImage_read20_buffer_ja_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageRead20BufferJaDecoded.instruction
      before before.memory [] (fullImageRead20BufferJaArch before) before.memory :=
  ExecutionData.Action.conditional .a 3 before before.memory

def fullImageRead20BufferJaData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRead20BufferJaConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []
def fullImageRead20BufferJaRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageRead20BufferJaDecoded.instruction before.bus.machine
    (fullImageRead20BufferJaData queued site before) (fullImageRead20BufferJaArch before.bus.machine.arch)
def fullImageRead20BufferJaReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead20BufferJaRetired queued profiles site before) before.inputs

theorem fullImage_read20_buffer_ja_event_step (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageRead20BufferJaBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x77] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : before.bus.machine.busOwner=.cpu)
    (platform : environment.platform=OperandBus.ramPlatform) (coherent : before.world=before.bus.machine.arch.memory)
    (running : before.bus.machine.mode=.running) (noReset : before.inputs.reset=false)
    (previousReset : before.previousReset=false) (boundary : before.phase=.boundary)
    (idle : before.bus.cycleActive=false) (noAcknowledge : before.bus.acknowledge=none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr=.executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead20BufferJaEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageRead20BufferJaReturned queued profiles site before)) := by
  let parsed := fullImageRead20BufferJaParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageRead20BufferJaData queued site before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageRead20BufferJaData,fullImageRead20BufferJaConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageRead20BufferJaRetired queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageRead20BufferJaData queued site before) (fullImageRead20BufferJaArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 fullImageRead20BufferJaDecoded.instruction
          (fullImageRead20BufferJaData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch];exact fullImage_read20_buffer_ja_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by refine ⟨noReset,previousReset,?_⟩;rw [running];decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageRead20BufferJaRetired queued profiles site before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_read20_buffer_ja_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch=fullImageRead20BufferJaArch before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch fullImageRead20BufferJaDecoded.instruction before.bus.machine
    {(fullImageRead20BufferJaData queued site before).bus.machine with arch:=fullImageRead20BufferJaArch before.bus.machine.arch}
    .completed profiles.trapSampling

theorem fullImage_read20_buffer_ja_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageRead20BufferJaBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch := by
  rw [fullImage_read20_buffer_ja_returned_arch,fullImage_read20_buffer_ja_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x77,3] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1];simp only [Nat.add_zero,byte0,byte1];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x77,3]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (.base (.base (.core (.branch .above 3)))),2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base (.base (.base (.core (.branch .above 3)))),2,decoded,.base false _ _ _⟩

theorem fullImage_read20_buffer_ja_returned_frame (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageRead20BufferJaReturned queued profiles site before).world=before.bus.machine.arch.memory ∧
    (fullImageRead20BufferJaReturned queued profiles site before).inputs=before.inputs := by
  have arch := fullImage_read20_buffer_ja_returned_arch queued profiles site before
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> rfl

theorem fullImage_read20_buffer_ja_returned_control (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.mode=.running ∧
    (fullImageRead20BufferJaReturned queued profiles site before).previousReset=before.previousReset ∧
    (fullImageRead20BufferJaReturned queued profiles site before).phase=before.phase ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.locked=false ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases queued <;> by_cases even : site%2=0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals simp [fullImageRead20BufferJaReturned,InputControl.afterInstruction,fullImageRead20BufferJaRetired,ExecutionPhases.retire,
    fullImageRead20BufferJaData,ExecutionPhases.begin,fullImageRead20BufferJaConsumed,even,fullImageRead20BufferJaDecoded,
    Retirement.finishData,Retirement.needsQueueReset,Retirement.completedMode,ControlFlow.conditionHolds,carry,zero,
    Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]

theorem fullImage_read20_buffer_ja_returned_decision (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (noNmi : before.bus.machine.pending.nmi=false)
    (noIntr : before.inputs.intr=false) (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.arch.flags
      (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.pending
      (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.recognition
      (fullImageRead20BufferJaReturned queued profiles site before).inputs.intr=.executeNext := by
  cases queued <;> by_cases even : site%2=0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageRead20BufferJaReturned,InputControl.afterInstruction,fullImageRead20BufferJaRetired,ExecutionPhases.retire,
      fullImageRead20BufferJaData,ExecutionPhases.begin,fullImageRead20BufferJaConsumed,even,fullImageRead20BufferJaDecoded,
      fullImageRead20BufferJaArch,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,carry,zero,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
      Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
      SectorLisp.X86.setIp,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read20_buffer_ja_returned_noGrant (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked=false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageRead20BufferJaReturned queued profiles site before).bus
      (fullImageRead20BufferJaReturned queued profiles site before).inputs.hold=none := by
  cases queued <;> by_cases even : site%2=0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals simpa [BusControl.grantDecision,fullImageRead20BufferJaReturned,InputControl.afterInstruction,fullImageRead20BufferJaRetired,
    ExecutionPhases.retire,fullImageRead20BufferJaData,ExecutionPhases.begin,fullImageRead20BufferJaConsumed,even,
    fullImageRead20BufferJaDecoded,Retirement.finishData,Retirement.needsQueueReset,ControlFlow.conditionHolds,carry,zero,
    Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked]
    using noGrant

theorem fullImage_read20_buffer_ja_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead20BufferJaReturned queued profiles site before) := by
  obtain ⟨regs,segments,memory,flags,world,inputs⟩ := fullImage_read20_buffer_ja_returned_frame queued profiles site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_read20_buffer_ja_returned_control queued profiles site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    (congrArg (fun f => f.trap) flags).trans pre.noTrap,fullImage_read20_buffer_ja_returned_noGrant queued profiles site before pre.unlocked pre.noGrant,
    fullImage_read20_buffer_ja_returned_decision queued profiles site before pre.noNmi pre.noIntr pre.noTrap⟩

theorem fullImage_read20_buffer_ja_returned_prefetch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.prefetch.bytes=
      (if ControlFlow.conditionHolds before.bus.machine.arch.flags .a then [] else (fullImageRead20BufferJaConsumed queued before.bus.machine site).prefetch.bytes) ∧
    (fullImageRead20BufferJaReturned queued profiles site before).bus.machine.prefetch.nextOffset=
      (if ControlFlow.conditionHolds before.bus.machine.arch.flags .a then (fullImageRead20BufferJaArch before.bus.machine.arch).ip
        else (fullImageRead20BufferJaConsumed queued before.bus.machine site).prefetch.nextOffset) := by
  cases queued <;> by_cases even : site%2=0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals simp [fullImageRead20BufferJaReturned,InputControl.afterInstruction,fullImageRead20BufferJaRetired,ExecutionPhases.retire,
    fullImageRead20BufferJaData,ExecutionPhases.begin,fullImageRead20BufferJaConsumed,even,fullImageRead20BufferJaDecoded,
    Retirement.finishData,Retirement.needsQueueReset,Retirement.completedMode,ControlFlow.conditionHolds,carry,zero,
    Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed]
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_decode
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_read
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_arch
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_action
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_event_step
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_arch
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_core
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_control
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_ready
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_ja_returned_prefetch
