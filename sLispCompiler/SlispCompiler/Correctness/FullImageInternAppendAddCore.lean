import SlispCompiler.Correctness.FullImageInternAppendAddEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_append_add_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) :
    (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch=fullImageInternAppendAddArch auxiliary before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternAppendAddReturned,fullImageInternAppendAddRetired,fullImageInternAppendAddData,fullImageInternAppendAddConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_intern_append_add_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageInternAppendAddBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_intern_append_add_returned_arch,fullImage_intern_append_add_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x01,0xc8] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x01,0xc8]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageInternAppendAddInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base fullImageInternAppendAddInstruction,2,decoded,.base auxiliary _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_append_add_returned_core
