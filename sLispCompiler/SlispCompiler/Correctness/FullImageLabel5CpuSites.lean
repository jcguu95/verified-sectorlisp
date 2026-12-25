import SlispCompiler.Correctness.FullImageNativeNodeCpuSteps
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem nativeLabel5_equalBranch_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+2)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeLabel5_equalBranch loaded cs ip
  have decoded := nativeDispatchRoot_equalBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeLabel5_equalSkip_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+4)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
        machine) := by
  have fetched := fetch_nativeLabel5_equalSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeLabel5_notSignBranch_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+10)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeLabel5NotSignBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeLabel5_notSignBranch loaded cs ip
  have decoded := nativeLabel5_notSignBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeLabel5_notSignSkip_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+12)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
        machine) := by
  have fetched := fetch_nativeLabel5_notSignSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeLabel5_runtimeJump_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+18)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false (nativeLabel5RuntimeJumpInstruction target) 3
        machine) := by
  have fetched := fetch_nativeLabel5_runtimeJump loaded cs ip
  have decoded := nativeLabel5_runtimeJump_decode target ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeLabel5_equalJump_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (nativeLabel5EqualJumpInstruction target equalTarget) 3 machine) := by
  have fetched := fetch_nativeLabel5_equalJump loaded cs ip
  have decoded := nativeLabel5_equalJump_decode target equalTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeLabel5_notSignJump_step_cpu {image : Image} {machine : State}
    {target equalTarget notSignTarget : Nat}
    (loaded : NativeLabel5RouteLoaded image machine target equalTarget
      notSignTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (nativeLabel5NotSignJumpInstruction target notSignTarget) 3 machine) := by
  have fetched := fetch_nativeLabel5_notSignJump loaded cs ip
  have decoded := nativeLabel5_notSignJump_decode target notSignTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeLabel5NotSignBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem fullImage_native_test_ax_returned_cpu (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (auxiliary : Bool)
    (before : InputControl.State SectorLisp.X86.Memory) (bytes : FullImageNativeTestAxBytes before.bus.machine site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativeTestAxReturned queued profiles site auxiliary before).bus.machine.arch := by
  rw [fullImage_native_test_ax_returned_arch,fullImage_native_test_ax_arch]
  obtain ⟨byte0,byte1⟩ := bytes
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0x85,0xc0] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    have address (i : Nat) : (BitVec.ofNat 16 site : SectorLisp.X86.Word)+BitVec.ofNat 16 i=BitVec.ofNat 16 (site+i) := BitVec.ofNat_add_ofNat site i
    rw [address 0,address 1]
    simp only [Nat.add_zero,byte0,byte1]
    rfl
  have decoded := nativeLabel5_test_decode ((SectorLisp.X86.fetch before.bus.machine.arch).drop 2)
  simp only [nativeLabel5TestBytes] at decoded
  rw [←fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨auxiliary,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded]⟩

end SlispCompiler.Correctness
