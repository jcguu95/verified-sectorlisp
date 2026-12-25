import SlispCompiler.Correctness.FullImageNativeApplicationPushBridge
import SlispCompiler.Correctness.FullImageNativeMoveDiQueue
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- One-byte native PUSH preserves the actual RAM successor from aligned refill.
Queued opcodes occur at odd sites; no guessed fresh successor is assumed.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_application_push_queue (queued : Bool) (machine : Machine) (site : Nat) (successor : Byte)
    (fixed : machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (next : machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (nextByte : machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=successor) :
    (fullImageNativeApplicationPushConsumed queued machine).prefetch.bytes=(if site%2=0 then [successor] else []) ∧
    (fullImageNativeApplicationPushConsumed queued machine).prefetch.nextOffset=BitVec.ofNat 16 (site+1+(if site%2=0 then 1 else 0)) := by
  cases queued
  · have cursor : machine.prefetch.nextOffset=BitVec.ofNat 16 site := by simpa using next
    have aligned : (PrefetchBus.target machine).aligned=decide (site%2=0) := by
      change (BusAccess.Target.memory (SectorLisp.X86.physical (machine.arch.segments .cs) machine.prefetch.nextOffset)).aligned=_
      rw [cursor]
      exact fullImageCode_alignment machine site fixed (by omega)
    have high : BusAccess.highByte (fullImageRetCodeWord machine)=successor := by
      change BusAccess.highByte (SectorLisp.X86.read16 machine.arch.memory
        (SectorLisp.X86.physical (machine.arch.segments .cs) machine.prefetch.nextOffset))=successor
      rw [cursor]
      exact (fullImageCode_word_bytes machine site fixed bound).2.trans nextByte
    by_cases even : site%2=0
    · simp only [fullImageNativeApplicationPushConsumed,Bool.false_eq_true,ite_false,fullImageRetFreshConsumed,aligned,even,
        decide_true,ite_true,high,cursor]
      exact ⟨trivial,by simpa [Nat.add_assoc] using (BitVec.ofNat_add_ofNat (n:=16) site 2)⟩
    · simp only [fullImageNativeApplicationPushConsumed,Bool.false_eq_true,ite_false,fullImageRetFreshConsumed,aligned,even,
        decide_false,ite_false,cursor,Nat.add_zero]
      exact ⟨trivial,BitVec.ofNat_add_ofNat site 1⟩
  · have odd := oddQueued rfl
    have notEven : ¬ site%2=0 := by omega
    simp only [fullImageNativeApplicationPushConsumed,ite_true,notEven,ite_false,Nat.add_zero,Prefetch.consume,next]
    exact ⟨trivial,trivial⟩

theorem fullImage_native_application_push_returned_queue (kind : NativeApplicationPushKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) (site : Nat) (successor : Byte)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (site+1)))=successor) :
    (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.prefetch.bytes=(if site%2=0 then [successor] else []) ∧
    (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+1+(if site%2=0 then 1 else 0)) := by
  rw [fullImage_native_application_push_prefetch]
  exact fullImage_native_application_push_queue queued before.bus.machine site successor fixed bound next oddQueued nextByte
end SlispCompiler.Correctness
