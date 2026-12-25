import SlispCompiler.Correctness.FullImageInternAppendAddFrames
import SlispCompiler.Correctness.FullImageAtomTailCode
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_intern_append_add_returned_cpu (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageInternAppendAddBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageInternAppendAddReturned queued profiles site auxiliary before).bus.machine.arch := by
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
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨auxiliary,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩



end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_intern_append_add_returned_cpu
