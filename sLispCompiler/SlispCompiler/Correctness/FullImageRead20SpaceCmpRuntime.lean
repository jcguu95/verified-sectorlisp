import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageApplyDispatchAction
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
set_option autoImplicit false
/- Actual native label20+2 CMP AL,32 uses RAM/operand/retirement control;
no successful branch, source child or firmware history is assumed.
Aided by Muse Spark and Codex. -/

/- Real AL/immediate CMP reads both operands, defines all six arithmetic flags
and suppresses destination writes. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageRead20SpaceCmpDecoded (immediate : Byte) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .cmp .byte (.reg .al) (.immediate immediate)
  formValid:=by trivial,length:=2,remaining:=[] }
def fullImageRead20SpaceCmpInstruction (immediate : Byte) : SectorLisp.X86.RuntimeCore.Instruction :=
  .base (.base (.core (.aluByte .cmp .al (.immediate immediate))))
def fullImageRead20SpaceCmpArch (immediate : Byte) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .byte .cmp (SectorLisp.X86.readByteReg before .al) immediate before.flags false)) 2

theorem fullImage_read20_space_cmp_byte_result (left right : Byte) :
    Arithmetic.carryResult .byte .sbb left right false=left-right := by
  apply BitVec.eq_of_toNat_eq
  simp [Arithmetic.carryResult,Arithmetic.carryResultNat,
    Arithmetic.modulus,Width.bits,BitVec.toNat_sub,BitVec.toNat_ofNat]
  have bound := right.isLt
  congr 1
  omega

theorem fullImage_read20_space_cmp_byte_flags (left right : Byte) (old : Flags) :
    Arithmetic.aluFlags .byte .cmp left right old false=
      SectorLisp.X86.byteAluFlags .cmp left right old := by
  have leftBound := left.isLt
  have rightBound := right.isLt
  unfold Arithmetic.aluFlags Arithmetic.carryFlags
  dsimp only
  rw [fullImage_read20_space_cmp_byte_result]
  simp [Arithmetic.signedCarryTotal,Arithmetic.signedValue,Arithmetic.modulus,Width.bits,
    SectorLisp.X86.byteAluFlags,SectorLisp.X86.byteAluResult,
    Arithmetic.lowByteParity,SectorLisp.X86.evenByteParity]
  have leftLow : left.toNat < 128 ↔ ¬ 128 ≤ left.toNat := by omega
  have rightLow : right.toNat < 128 ↔ ¬ 128 ≤ right.toNat := by omega
  by_cases leftHigh : 128 ≤ left.toNat <;>
    by_cases rightHigh : 128 ≤ right.toNat <;>
    by_cases resultHigh : 128 ≤ (left-right).toNat
  all_goals
    simp only [BitVec.toNat_sub,show 2^8=256 by rfl] at resultHigh
    simp [leftLow,rightLow,leftHigh,rightHigh,resultHigh]
    refine ⟨rfl,?_⟩
    omega

theorem fullImage_read20_space_cmp_arch (immediate : Byte) (before : ArchitecturalState) :
    fullImageRead20SpaceCmpArch immediate before=SectorLisp.X86.RuntimeCore.execute false (fullImageRead20SpaceCmpInstruction immediate) 2 before := by
  unfold fullImageRead20SpaceCmpArch
  rw [fullImage_read20_space_cmp_byte_flags]
  rfl

theorem fullImage_read20_space_cmp_action (immediate : Byte) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead20SpaceCmpDecoded immediate).instruction
      before before.memory [] (fullImageRead20SpaceCmpArch immediate before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.compare .byte (.reg .al) (.immediate immediate) before
      before.memory before.memory before.memory (SectorLisp.X86.readByteReg before .al) immediate [] []
      (OperandBus.Read.byteRegister .al before.memory)
      (ArithmeticBus.ReadSource.immediate (width:=.byte) immediate before.memory))
end SlispCompiler.Correctness

/- Actual byte-immediate CMP AL with six defined status flags and no register write.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImage_read20_space_cmp_decode (immediate : Byte) : decode [0x3c,immediate]=.ok (fullImageRead20SpaceCmpDecoded immediate) := rfl

def fullImageRead20SpaceCmpConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageRead20SpaceCmpEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0x3c (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageRead20SpaceCmpBytes (immediate : Byte) (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x3c ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=immediate

theorem fullImage_read20_space_cmp_read (immediate : Byte) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead20SpaceCmpBytes immediate machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x3c] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageRead20SpaceCmpEvents queued machine site) [0x3c,immediate]
      (fullImageRead20SpaceCmpConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=immediate at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageRead20SpaceCmpEvents,fullImageRead20SpaceCmpConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageRead20SpaceCmpEvents,fullImageRead20SpaceCmpConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageRead20SpaceCmpParsed (immediate : Byte) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageRead20SpaceCmpBytes immediate machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x3c] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRead20SpaceCmpConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageRead20SpaceCmpEvents queued machine site
  bytes := [0x3c,immediate], decoded := (fullImageRead20SpaceCmpDecoded immediate)
  actualParse := fullImage_read20_space_cmp_decode immediate
  exhausted := rfl
  read := fullImage_read20_space_cmp_read immediate queued machine site bytes fixed bound queue next oddQueued owner }

end SlispCompiler.Correctness

/- Actual byte-immediate CMP AL with six defined status flags and no register write.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageRead20SpaceCmpData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRead20SpaceCmpConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageRead20SpaceCmpRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageRead20SpaceCmpDecoded immediate).instruction before.bus.machine
    (fullImageRead20SpaceCmpData queued site before)
    (fullImageRead20SpaceCmpArch immediate before.bus.machine.arch)

def fullImageRead20SpaceCmpReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead20SpaceCmpRetired queued profiles site immediate before) before.inputs

theorem fullImage_read20_space_cmp_event_step (queued : Bool) {site : Nat} {immediate : Byte}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageRead20SpaceCmpBytes immediate before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x3c] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageRead20SpaceCmpEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageRead20SpaceCmpReturned queued profiles site immediate before)) := by
  let parsed := fullImageRead20SpaceCmpParsed immediate queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageRead20SpaceCmpData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageRead20SpaceCmpData,fullImageRead20SpaceCmpConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageRead20SpaceCmpRetired queued profiles site immediate before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageRead20SpaceCmpData queued site before)
      (fullImageRead20SpaceCmpArch immediate before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageRead20SpaceCmpDecoded immediate).instruction
          (fullImageRead20SpaceCmpData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_read20_space_cmp_action immediate profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageRead20SpaceCmpRetired queued profiles site immediate before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness

/- Actual byte-immediate CMP AL with six defined status flags and no register write.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_read20_space_cmp_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) :
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch=fullImageRead20SpaceCmpArch immediate before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20SpaceCmpReturned,fullImageRead20SpaceCmpRetired,fullImageRead20SpaceCmpData,fullImageRead20SpaceCmpConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_read20_space_cmp_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) (bytes : FullImageRead20SpaceCmpBytes immediate before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch := by
  rw [fullImage_read20_space_cmp_returned_arch,fullImage_read20_space_cmp_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x3c,immediate.toNat] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x3c,immediate.toNat]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (fullImageRead20SpaceCmpInstruction immediate),2) := by
    change some ((.base (.base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 immediate.toNat)))))) : SectorLisp.X86.ArchitectureCore.Instruction),2)=_
    rw [BitVec.ofNat_toNat]
    rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base (fullImageRead20SpaceCmpInstruction immediate),2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

set_option autoImplicit false
/- Actual byte-immediate CMP AL with six defined status flags and no register write.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_read20_space_cmp_returned_frame (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory) :
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch = fullImageRead20SpaceCmpArch immediate before.bus.machine.arch ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.prefetch = (fullImageRead20SpaceCmpConsumed queued before.bus.machine site).prefetch ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).world = before.bus.machine.arch.memory ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).inputs = before.inputs := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20SpaceCmpReturned,fullImageRead20SpaceCmpRetired,fullImageRead20SpaceCmpData,fullImageRead20SpaceCmpConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_space_cmp_returned_control (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory) :
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.mode = .running ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).previousReset = before.previousReset ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).phase = before.phase ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.locked = false ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20SpaceCmpReturned,fullImageRead20SpaceCmpRetired,fullImageRead20SpaceCmpData,fullImageRead20SpaceCmpConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_space_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.arch.flags
      (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.pending
      (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus.machine.recognition
      (fullImageRead20SpaceCmpReturned queued profiles site immediate before).inputs.intr = .executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20SpaceCmpReturned,fullImageRead20SpaceCmpRetired,fullImageRead20SpaceCmpData,fullImageRead20SpaceCmpConsumed,even,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageRead20SpaceCmpDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead20SpaceCmpArch,ExecutionData.advance,ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,

        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read20_space_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (immediate : Byte) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead20SpaceCmpReturned queued profiles site immediate before).bus
      (fullImageRead20SpaceCmpReturned queued profiles site immediate before).inputs.hold = none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead20SpaceCmpReturned,fullImageRead20SpaceCmpRetired,fullImageRead20SpaceCmpData,fullImageRead20SpaceCmpConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead20SpaceCmpDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked] using noGrant

theorem fullImage_read20_space_cmp_returned_ready (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead20SpaceCmpReturned queued profiles site immediate before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_read20_space_cmp_returned_frame profiles queued site immediate before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read20_space_cmp_returned_control profiles queued site immediate before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_read20_space_cmp_returned_noGrant profiles queued site immediate before pre.unlocked pre.noGrant,
    fullImage_read20_space_cmp_returned_decision profiles queued site immediate before pre.noNmi pre.noIntr pre.noTrap⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_byte_result
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_byte_flags
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_arch
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_action
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_decode
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_read
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_event_step
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_arch
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_core
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_control
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_read20_space_cmp_returned_ready
