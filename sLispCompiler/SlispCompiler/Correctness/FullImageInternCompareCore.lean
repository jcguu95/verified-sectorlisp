import SlispCompiler.Correctness.FullImageInternCompareEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The actual CMP RAM read have the same decoded CPU and event output.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_compare_returned_core
    (profiles : ExecutionData.Profiles)
    (queued : Bool) (site : Nat) (before : InputControl.State Memory)
    (bytes : FullImageInternCompareBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageInternCompareReturned profiles queued site before).bus.machine.arch ∧
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageInternCompareReturned profiles queued site before).bus.machine.arch := by
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x38,0x3d] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry,BitVec.ofNat_add_ofNat site 0,BitVec.ofNat_add_ofNat site 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode
      ([0x38,0x3d]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageInternCompareInstruction,2) := by
    rfl
  rw [←fetched,List.take_append_drop] at decoded
  have actual := (fullImage_intern_compare_returned_frame profiles queued site before).1
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageInternCompareReturned profiles queued site before).bus.machine.arch := by
    rw [actual,fullImage_intern_compare_arch]
    exact ⟨_,2,decoded,.base false _ _ _⟩
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageInternCompareReturned profiles queued site before).bus.machine.arch := by
    rw [actual,fullImage_intern_compare_arch]
    exact fullImageCons_base_cpu decoded
  exact ⟨core,cpu⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_compare_returned_core
