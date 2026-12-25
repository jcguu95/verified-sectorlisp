/- Actual native SUB BP,CX; aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternSubEvents
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_intern_sub_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) :
    (fullImageInternSubReturned queued profiles site before).bus.machine.arch=fullImageInternSubArch before.bus.machine.arch := by
  cases queued <;> by_cases even : site%2=0
  all_goals simp only [fullImageInternSubReturned,fullImageInternSubRetired,fullImageInternSubData,fullImageInternSubConsumed,
    even,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem fullImage_intern_sub_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageInternSubBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternSubReturned queued profiles site before).bus.machine.arch := by
  rw [fullImage_intern_sub_returned_arch,fullImage_intern_sub_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x29,0xcd] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x29,0xcd]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageInternSubInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  exact ⟨.base fullImageInternSubInstruction,2,decoded,.base false _ _ _⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_sub_returned_core
