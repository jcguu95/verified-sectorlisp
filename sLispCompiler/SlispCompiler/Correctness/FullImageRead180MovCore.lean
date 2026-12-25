/- Actual MOV DX,BP parsing/event/CPU/control source, preserves true RAM and scheduler; DX now carries pending. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageRead180MovEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullImage_read180_mov_core_decode (suffix : List Nat) :
    SectorLisp.X86.ArchitectureCore.decode ([0x89,0xea]++suffix)=
      some (.base (.base (.base (.core (.mov (.reg .dx) (.reg .bp))))),2) := rfl

theorem fullImage_read180_mov_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageRead180MovReturned queued profiles site before).bus.machine.arch=fullImageRead180MovArch before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageRead180MovReturned,fullImageRead180MovRetired,fullImageRead180MovData,fullImageRead180MovConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_read180_mov_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageRead180MovBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRead180MovReturned queued profiles site before).bus.machine.arch := by
  rw [fullImage_read180_mov_returned_arch,fullImage_read180_mov_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x89,0xea] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := fullImage_read180_mov_core_decode ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base (.base (.base (.core (.mov (.reg .dx) (.reg .bp))))),2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_core_decode

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_arch

#print axioms SlispCompiler.Correctness.fullImage_read180_mov_returned_core
