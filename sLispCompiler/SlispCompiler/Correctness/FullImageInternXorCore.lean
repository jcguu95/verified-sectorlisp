/- Actual native XOR DI,DI; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternXorEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_xor_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) :
    (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch=fullImageInternXorArch auxiliary before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternXorReturned,fullImageInternXorRetired,fullImageInternXorData,fullImageInternXorConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_intern_xor_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageInternXorBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternXorReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_intern_xor_returned_arch,fullImage_intern_xor_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x31,0xff] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x31,0xff]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageInternXorInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base fullImageInternXorInstruction,2,decoded,.base auxiliary _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_xor_returned_core
