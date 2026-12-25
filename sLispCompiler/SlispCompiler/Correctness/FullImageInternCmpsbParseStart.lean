import SlispCompiler.Correctness.FullImageInternCmpsbExecution
import SlispCompiler.Correctness.FullImageInternCompareAction
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual F3 A6 byte fetch begins the REPE controller with real raw prefixes.
Aided by Muse Spark and Codex. -/
def fullImageInternCmpsbDecoded : Decoded := {
  rawPrefixes:=[.repeat .f3],prefixAssessment:=assessPrefixes [.repeat .f3],
  instruction:=.string .cmps .byte,formValid:=by decide,length:=2,remaining:=[] }
theorem fullImage_intern_cmpsb_decode : decode [0xf3,0xa6]=.ok fullImageInternCmpsbDecoded := rfl
def fullImageInternCmpsbConsumed (queued : Bool) (machine : Machine) (site : Nat) : Machine :=
  if queued then fullImageGcPairConsumed machine (BitVec.ofNat 16 (site+1)) (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoConsumed machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairConsumed machine (BitVec.ofNat 16 site)

def fullImageInternCmpsbEvents (queued : Bool) (machine : Machine) (site : Nat) : List PrefetchBus.Event :=
  if queued then fullImageGcPairEvents machine (BitVec.ofNat 16 (site+1)) 0xf3 (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))
  else if site%2=0 then fullImageFreshTwoEvents true machine (BitVec.ofNat 16 site)
  else fullImageFreshOddPairEvents machine (BitVec.ofNat 16 site)

def FullImageInternCmpsbBytes (machine : Machine) (site : Nat) : Prop :=
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 site))=0xf3 ∧
  machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=0xa6

theorem fullImage_intern_cmpsb_read (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternCmpsbBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0xf3] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageInternCmpsbEvents queued machine site) [0xf3,0xa6]
      (fullImageInternCmpsbConsumed queued machine site) machine.arch.memory := by
  obtain ⟨byte0,byte1⟩ := bytes
  have pair := fullImageCode_word_bytes machine site fixed bound
  have low := pair.1.trans byte0
  have high := pair.2.trans byte1
  have low1 := (fullImageRam_read16_lowByte machine.arch.memory
    (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).trans byte1
  change BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=0xa6 at low1
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  cases queued
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at queue next
    simp only [fullImageInternCmpsbEvents,fullImageInternCmpsbConsumed,Bool.false_eq_true,ite_false]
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
    simp only [fullImageInternCmpsbEvents,fullImageInternCmpsbConsumed,ite_true]
    have parity := oddQueued rfl
    have aligned : (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))).aligned=true := by
      change fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 (site+1))=true
      rw [fullImageCode_alignment machine (site+1) fixed (by omega)];simp [Nat.add_mod,parity]
    simpa only [low1] using fullImageGc_queued_pair queue next owner aligned (word := fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1))) rfl

def fullImageInternCmpsbParsed (queued : Bool) (machine : Machine) (site : Nat)
    (bytes : FullImageInternCmpsbBytes machine site) (fixed : machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : machine.prefetch.bytes=if queued then [0xf3] else [])
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageInternCmpsbConsumed queued machine site)
      machine.arch.memory machine.arch.memory := {
  events := fullImageInternCmpsbEvents queued machine site
  bytes := [0xf3,0xa6], decoded := fullImageInternCmpsbDecoded
  actualParse := fullImage_intern_cmpsb_decode
  exhausted := rfl
  read := fullImage_intern_cmpsb_read queued machine site bytes fixed bound queue next oddQueued owner }



def fullImageInternCmpsbStarted (queued : Bool) (site : Nat) (before : InputControl.State Memory) : RepeatControl.State Memory :=
  RepeatControl.start {before.bus with machine:=fullImageInternCmpsbConsumed queued before.bus.machine site}
    before.world before.inputs [.repeat .f3] 2 .cmps .byte .f3

theorem fullImage_intern_cmpsb_started (queued : Bool) {site : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageInternCmpsbBytes before.bus.machine site) (fixed : before.bus.machine.arch.segments .cs=0x2000)
    (bound : site+2≤65536) (queue : before.bus.machine.prefetch.bytes=if queued then [0xf3] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) (forward : before.bus.machine.arch.flags.direction=false) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.repeatStarted (fullImageInternCmpsbEvents queued before.bus.machine site))
      (.repeating (fullImageInternCmpsbStarted queued site before)) ∧
    FullImageInternCmpsbRepQuiet (fullImageInternCmpsbStarted queued site before) := by
  let parsed := fullImageInternCmpsbParsed queued before.bus.machine site bytes fixed bound queue cursor oddQueued ready.owner
  have started : RepeatControl.Start environment.platform before.bus before.world before.inputs
      (fullImageInternCmpsbEvents queued before.bus.machine site) (fullImageInternCmpsbStarted queued site before) := by
    rw [platform,ready.world]
    simpa only [parsed,fullImageInternCmpsbParsed,fullImageInternCmpsbDecoded,fullImageInternCmpsbStarted,ready.world] using
      (RepeatControl.Start.parsed before.bus.machine (fullImageInternCmpsbConsumed queued before.bus.machine site)
        before.bus.machine.arch.memory before.bus.machine.arch.memory before.inputs parsed
        {before.bus with machine:=fullImageInternCmpsbConsumed queued before.bus.machine site} .cmps .byte .f3
        ready.running ready.noReset rfl ready.idle ready.acknowledge rfl rfl (by change assessPrefixes [.repeat .f3] ≠ .repeatedClass;decide) ready.decision)
  have operate : InputControl.CanOperate before := ⟨ready.noReset,ready.previousReset,by rw [ready.running];decide⟩
  have quiet : FullImageInternCmpsbRepQuiet (fullImageInternCmpsbStarted queued site before) := by
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternCmpsbStarted,fullImageInternCmpsbConsumed,Bool.false_eq_true,even,ite_true,ite_false]
    all_goals refine ⟨ready.owner,ready.idle,ready.acknowledge,?_,ready.noReset,ready.world,forward,rfl,rfl,rfl,rfl,ready.decision⟩
    all_goals simpa [BusControl.grantDecision,RepeatControl.start,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed] using ready.noGrant
  exact ⟨.repeatStarted before (fullImageInternCmpsbStarted queued site before) _ operate ready.boundary started,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_decode
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_read
#print axioms SlispCompiler.Correctness.fullImage_intern_cmpsb_started
