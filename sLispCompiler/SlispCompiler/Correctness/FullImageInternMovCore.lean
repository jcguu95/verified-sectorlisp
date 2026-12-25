import SlispCompiler.Correctness.FullImageInternMovEvents
import SectorLisp.X86.InternPreparationRep
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual89FD MOV BP,DI has matching architecture and runtime decoded steps.
The RAM fetch certificate covers the same returned event state. Aided by Muse Spark and Codex. -/
theorem fullImage_intern_mov_returned_core (profiles : ExecutionData.Profiles) (queued : Bool) (site : Nat)
    (before : InputControl.State Memory) (bytes : FullImageInternMovBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternMovReturned profiles queued site before).bus.machine.arch ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageInternMovReturned profiles queued site before).bus.machine.arch := by
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x89,0xfd] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    rw [BitVec.ofNat_add_ofNat site 0,BitVec.ofNat_add_ofNat site 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x89,0xfd]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base (SectorLisp.X86.internPreparationInstruction .lengthStart),2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have actual := (fullImage_intern_mov_returned_frame profiles queued site before).1
  have semanticArch : fullImageInternMovArch before.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (SectorLisp.X86.internPreparationInstruction .lengthStart) 2 before.bus.machine.arch := rfl
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageInternMovReturned profiles queued site before).bus.machine.arch := by
    rw [actual,semanticArch];exact ⟨.base (SectorLisp.X86.internPreparationInstruction .lengthStart),2,decoded,.base false _ _ _⟩
  have runtimeDecoded : SectorLisp.X86.RuntimeCore.decode ([0x89,0xfd]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some ((SectorLisp.X86.internPreparationInstruction .lengthStart),2) := rfl
  rw [←fetched,List.take_append_drop] at runtimeDecoded
  exact ⟨core,SectorLisp.X86.ArchitectureCore.base_step_restrict runtimeDecoded core⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_mov_returned_core
