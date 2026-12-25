import SlispCompiler.Correctness.FullImageNativeJneFrames

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Two consumed bytes retain the real third RAM byte exactly at odd sites. -/
theorem fullImage_native_jne_consumed_queue (queued : Bool) (machine : Machine) (site : Nat) (opcode : Byte)
    (fixed : machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))=opcode)
    (oddQueued : queued=true → site%2=1) :
    (fullImageNativeJneConsumed queued machine site).prefetch.bytes=(if site%2=0 then [] else [opcode]) ∧
    (fullImageNativeJneConsumed queued machine site).prefetch.nextOffset=BitVec.ofNat 16 (site+2+(if site%2=0 then 0 else 1)) := by
  have high := (fullImageCode_word_bytes machine (site+1) fixed bound).2
  have byte : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (site+1)))=opcode :=
    high.trans (by simpa only [Nat.add_assoc] using nextByte)
  have cursor1 : (BitVec.ofNat 16 site : Word)+1=BitVec.ofNat 16 (site+1) := BitVec.ofNat_add_ofNat site 1
  have cursor2 : (BitVec.ofNat 16 site : Word)+2=BitVec.ofNat 16 (site+2) := BitVec.ofNat_add_ofNat site 2
  have cursor3 : (BitVec.ofNat 16 (site+1) : Word)+2=BitVec.ofNat 16 (site+3) := BitVec.ofNat_add_ofNat (site+1) 2
  cases queued
  · by_cases even : site%2=0
    · simp only [fullImageNativeJneConsumed,Bool.false_eq_true,ite_false,even,ite_true,fullImageFreshTwoConsumed,cursor2,Nat.add_zero]
      constructor <;> first | exact True.intro | rfl
    · simp only [fullImageNativeJneConsumed,Bool.false_eq_true,ite_false,even,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,cursor1,cursor3,byte]
      constructor <;> first | exact True.intro | rfl
  · have odd : site%2≠0 := by have := oddQueued rfl;omega
    simp only [fullImageNativeJneConsumed,ite_true,odd,ite_false,fullImageGcPairConsumed,cursor3,byte]
    constructor <;> first | exact True.intro | rfl

theorem fullImage_native_jne_arch_ip (machine : ArchitecturalState) :
    (fullImageNativeJneArch  machine).ip=if fullImageNativeJneTaken machine then machine.ip+2+3 else machine.ip+2 := rfl

/-- The actual retirement queue uses the actual comparison flags. -/
theorem fullImage_native_jne_returned_successor_queue (queued : Bool)
    (profiles : ExecutionData.Profiles) (site : Nat) (before : InputControl.State Memory) (opcode : Byte)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+2)))=opcode)
    (oddQueued : queued=true → site%2=1) :
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.prefetch.bytes =
      (if fullImageNativeJneTaken before.bus.machine.arch then [] else if site%2=0 then [] else [opcode]) ∧
    (fullImageNativeJneReturned  queued profiles site before).bus.machine.prefetch.nextOffset =
      (if fullImageNativeJneTaken before.bus.machine.arch then (fullImageNativeJneArch  before.bus.machine.arch).ip
       else BitVec.ofNat 16 (site+2+(if site%2=0 then 0 else 1))) := by
  rw [fullImage_native_jne_returned_queue]
  obtain ⟨bytes,cursor⟩ := fullImage_native_jne_consumed_queue queued before.bus.machine site opcode fixed bound nextByte oddQueued
  cases choice : fullImageNativeJneTaken before.bus.machine.arch <;> simp [choice,bytes,cursor]

/-- The genuine JNE successor IP is computed from the actual zero flag. -/
theorem fullImage_native_jne_site_ip (machine : ArchitecturalState) (site : Nat)
    (entry : machine.ip=BitVec.ofNat 16 site) :
    (fullImageNativeJneArch machine).ip=BitVec.ofNat 16 (site+(if machine.flags.zero then 2 else 5)) := by
  rw [fullImage_native_jne_arch_ip,entry]
  cases zero : machine.flags.zero <;>
    simp [fullImageNativeJneTaken,ControlFlow.conditionHolds,zero,BitVec.ofNat_add_ofNat,Nat.add_assoc]

end SlispCompiler.Correctness
