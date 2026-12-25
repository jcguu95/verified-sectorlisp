import SlispCompiler.Correctness.FullImageInternIncEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both CPU decoders use the same actual45 RAM byte as the event endpoint.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_inc_returned_arch (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageInternIncReturned queued profiles before).bus.machine.arch=fullImageInternIncArch before.bus.machine.arch := by
  cases queued <;> simp only [fullImageInternIncReturned,fullImageInternIncRetired,fullImageInternIncData,
    fullImageInternIncConsumed,ite_true,Bool.false_eq_true,ite_false] <;> rfl
theorem fullImage_intern_inc_returned_core (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat)
    (before : InputControl.State Memory)
    (byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 site))=0x45)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternIncReturned queued profiles before).bus.machine.arch ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageInternIncReturned queued profiles before).bus.machine.arch := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x45] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry,BitVec.ofNat_add_ofNat site 0]
    simp only [Nat.add_zero,byte]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x45]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base fullImageInternIncInstruction,1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternIncReturned queued profiles before).bus.machine.arch := by
    rw [fullImage_intern_inc_returned_arch,fullImage_intern_inc_arch]
    exact ⟨.base fullImageInternIncInstruction,1,decoded,.base false _ _ _⟩
  have runtimeDecoded : SectorLisp.X86.RuntimeCore.decode ([0x45]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (fullImageInternIncInstruction,1) := rfl
  rw [←fetched,List.take_append_drop] at runtimeDecoded
  exact ⟨core,SectorLisp.X86.ArchitectureCore.base_step_restrict runtimeDecoded core⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_inc_returned_core
