import SlispCompiler.Correctness.FullImageInternMovEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Compiler candidate-loop register moves, including actual RAM fetch and
retirement. Aided by Muse Spark and Codex. -/
inductive FullImageInternCandidateMoveKind where
  | count | candidate
  deriving DecidableEq
namespace FullImageInternCandidateMoveKind
def destination : FullImageInternCandidateMoveKind → SectorLisp.X86.Reg
  | .count => .cx | .candidate => .ax
def source : FullImageInternCandidateMoveKind → SectorLisp.X86.Reg
  | .count => .bp | .candidate => .di
def modrm : FullImageInternCandidateMoveKind → Byte
  | .count => 0xe9 | .candidate => 0xf8
def offset : FullImageInternCandidateMoveKind → Nat
  | .count => 2 | .candidate => 4
def nextByte : FullImageInternCandidateMoveKind → Byte
  | .count => 0x89 | .candidate => 0x38
end FullImageInternCandidateMoveKind

def fullImageInternCandidateMoveDecoded (kind : FullImageInternCandidateMoveKind) : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes [],
  instruction:=.mov .word (.reg kind.destination) (.operand (.reg kind.source)),
  formValid:=by cases kind <;> decide,length:=2,remaining:=[] }

theorem fullImage_intern_candidate_move_decode (kind : FullImageInternCandidateMoveKind) :
    decode [0x89,kind.modrm]=.ok (fullImageInternCandidateMoveDecoded kind) := by cases kind <;> rfl

def FullImageInternCandidateMoveBytes (kind : FullImageInternCandidateMoveKind) (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x89 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=kind.modrm
theorem fullImage_intern_candidate_move_read (kind : FullImageInternCandidateMoveKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternCandidateMoveBytes kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x89] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternMovEvents queued machine site) [0x89,kind.modrm]
      (fullImageInternMovConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=kind.modrm at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageInternMovEvents,fullImageInternMovConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageInternMovEvents,fullImageInternMovConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl


def fullImageInternCandidateMoveParsed (kind : FullImageInternCandidateMoveKind) (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternCandidateMoveBytes kind machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0x89] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternMovConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageInternMovEvents queued machine site
  bytes := [0x89,kind.modrm], decoded := fullImageInternCandidateMoveDecoded kind
  actualParse := fullImage_intern_candidate_move_decode kind
  exhausted := rfl
  read := fullImage_intern_candidate_move_read kind queued machine site bytes fixed bound queue next oddQueued owner }

def fullImageInternCandidateMoveArch (kind : FullImageInternCandidateMoveKind) (st : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.mov (.reg kind.destination) (.reg kind.source)) 2 st

theorem fullImage_intern_candidate_move_action (kind : FullImageInternCandidateMoveKind)
    (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageInternCandidateMoveDecoded kind).instruction
      st st.memory [] (fullImageInternCandidateMoveArch kind st) st.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word st (.reg kind.destination) (.operand (.reg kind.source)) (st.regs kind.source)
      st.memory st.memory st.memory [] [] (SectorLisp.X86.setReg st kind.destination (st.regs kind.source)) trivial
      (TransferBus.SourceRead.operand (.reg kind.source : Operand .word) (st.regs kind.source) st.memory st.memory []
        (OperandBus.Read.wordRegister kind.source st.memory))
      (OperandBus.Write.wordRegister kind.destination (st.regs kind.source) st.memory))
def fullImageInternCandidateMoveData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageInternMovConsumed queued before.bus.machine site}
    before.bus.machine.arch.memory []
def fullImageInternCandidateMoveRetired (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :=
  ExecutionPhases.retire profiles (fullImageInternCandidateMoveDecoded kind).instruction before.bus.machine
    (fullImageInternCandidateMoveData queued site before) (fullImageInternCandidateMoveArch kind before.bus.machine.arch)
def fullImageInternCandidateMoveReturned (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :=
  InputControl.afterInstruction before (fullImageInternCandidateMoveRetired kind profiles queued site before) before.inputs

theorem fullImage_intern_candidate_move_event_step (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory} {site : Nat} (queued : Bool)
    (bytes : FullImageInternCandidateMoveBytes kind before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : before.bus.machine.prefetch.bytes=if queued then [0x89] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageNativeEventReady before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageInternMovEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageInternCandidateMoveReturned kind profiles queued site before)) := by
  let parsed := fullImageInternCandidateMoveParsed kind queued before.bus.machine site bytes fixed bound queue next oddQueued quiet.owner
  have dataArch : (fullImageInternCandidateMoveData queued site before).bus.machine.arch=before.bus.machine.arch := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternCandidateMoveData,fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageInternCandidateMoveRetired kind profiles queued site before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageInternCandidateMoveData queued site before) (fullImageInternCandidateMoveArch kind before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageInternCandidateMoveDecoded kind).instruction
          (fullImageInternCandidateMoveData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch];exact fullImage_intern_candidate_move_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := ⟨quiet.noReset,quiet.previousReset,by rw [quiet.running];decide⟩
  exact .ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageInternCandidateMoveRetired kind profiles queued site before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)

theorem fullImage_intern_candidate_move_returned_frame (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch=fullImageInternCandidateMoveArch kind before.bus.machine.arch ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.prefetch=(fullImageInternMovConsumed queued before.bus.machine site).prefetch ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.segments=before.bus.machine.arch.segments ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.flags=before.bus.machine.arch.flags ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.ip=before.bus.machine.arch.ip+2 ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.regs kind.destination=before.bus.machine.arch.regs kind.source ∧
    (∀ reg,reg≠kind.destination → (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).inputs=before.inputs ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).world=before.bus.machine.arch.memory := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCandidateMoveReturned,fullImageInternCandidateMoveRetired,fullImageInternCandidateMoveData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false]
  all_goals refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  all_goals first
  | (intro reg apart;change (if reg=kind.destination then before.bus.machine.arch.regs kind.source else before.bus.machine.arch.regs reg)=before.bus.machine.arch.regs reg;exact ite_eq_right apart)
  | (change (if kind.destination=kind.destination then before.bus.machine.arch.regs kind.source else before.bus.machine.arch.regs kind.destination)=before.bus.machine.arch.regs kind.source;simp)

theorem fullImage_intern_candidate_move_returned_control (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory) :
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.busOwner=before.bus.machine.busOwner ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.mode=.running ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).previousReset=before.previousReset ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).phase=before.phase ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.cycleActive=before.bus.cycleActive ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.acknowledge=before.bus.acknowledge ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.locked=false ∧
    (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.pending.nmi=before.bus.machine.pending.nmi := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCandidateMoveReturned,fullImageInternCandidateMoveRetired,fullImageInternCandidateMoveData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_intern_candidate_move_returned_decision (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false) (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.arch.flags
      (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.pending
      (fullImageInternCandidateMoveReturned kind profiles queued site before).bus.machine.recognition
      (fullImageInternCandidateMoveReturned kind profiles queued site before).inputs.intr=.executeNext := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCandidateMoveReturned,fullImageInternCandidateMoveRetired,fullImageInternCandidateMoveData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false]
  all_goals cases sampling : profiles.trapSampling <;>
    simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternCandidateMoveDecoded,fullImageInternCandidateMoveArch,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
      InterruptControl.chooseBoundary,SectorLisp.X86.execute,SectorLisp.X86.writeOperand,SectorLisp.X86.readOperand,
      SectorLisp.X86.setIp,SectorLisp.X86.setReg,sampling,noNmi,noIntr,noTrap]

theorem fullImage_intern_candidate_move_returned_noGrant (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageInternCandidateMoveReturned kind profiles queued site before).bus
      (fullImageInternCandidateMoveReturned kind profiles queued site before).inputs.hold=none := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternCandidateMoveReturned,fullImageInternCandidateMoveRetired,fullImageInternCandidateMoveData,
    fullImageInternMovConsumed,Bool.false_eq_true,even,ite_true,ite_false]
  all_goals simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageInternCandidateMoveDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_intern_candidate_move_returned_ready (kind : FullImageInternCandidateMoveKind) (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) : FullImageNativeEventReady before (fullImageInternCandidateMoveReturned kind profiles queued site before) := by
  obtain ⟨_,_,_,memory,flags,_,_,_,inputs,world⟩ := fullImage_intern_candidate_move_returned_frame kind profiles queued site before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_intern_candidate_move_returned_control kind profiles queued site before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    (congrArg (fun f : Flags => f.trap) flags).trans pre.noTrap,
    fullImage_intern_candidate_move_returned_noGrant kind profiles queued site before pre.unlocked pre.noGrant,
    fullImage_intern_candidate_move_returned_decision kind profiles queued site before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_decode
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_read
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_action
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_event_step
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_returned_control
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_intern_candidate_move_returned_ready
