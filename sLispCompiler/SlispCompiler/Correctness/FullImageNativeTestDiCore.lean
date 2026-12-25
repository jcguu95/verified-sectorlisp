import SlispCompiler.Correctness.FullImageNativeTestDiEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_test_di_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) :
    (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch=fullImageNativeTestDiArch auxiliary before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageNativeTestDiReturned,fullImageNativeTestDiRetired,fullImageNativeTestDiData,fullImageNativeTestDiConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_native_test_di_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageNativeTestDiBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeTestDiReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_native_test_di_returned_arch,fullImage_native_test_di_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x85,0xff] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x85,0xff]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageTestDiInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base fullImageTestDiInstruction,2,decoded,.base auxiliary _ _ _⟩

end SlispCompiler.Correctness
