import SlispCompiler.Correctness.FullImageNativeTestAlFrames
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

/- The actual TEST AL RuntimeCore and event endpoint.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_native_test_al_returned_cpu (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State Memory) (bytes : FullImageNativeTestAlBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeTestAlReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_native_test_al_returned_arch,fullImage_native_test_al_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x84,0xc0] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x84,0xc0]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=
      some (.base fullImageTestAlInstruction,2) := by rfl
  rw [←fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨auxiliary,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩



end SlispCompiler.Correctness
