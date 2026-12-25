import SlispCompiler.Correctness.FullNativeDispatchSemantic
import SlispCompiler.Correctness.FullImageNativeNodeCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- CPU certificates for the actual native source-header instructions. Fetch
comes from compiler/assembler loaded bytes; base decode excludes BIOS fallback.
These keep the same explicit auxiliary value and canonical state as the
existing Core certificates, without assuming a successful history. -/
theorem nativeSourceCell_push_step_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellPushLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeSourceCellPushInstruction 1 machine) := by
  have fetched := fetch_nativeSourceCellPush loaded cs ip
  have decoded := nativeSourceCell_push_decode ((fetch machine).drop 1)
  have complete : 0x56 :: (fetch machine).drop 1 = fetch machine := by
    calc
      0x56 :: (fetch machine).drop 1 =
          (fetch machine).take 1 ++ (fetch machine).drop 1 := by simp [fetched]
      _ = fetch machine := List.take_append_drop 1 (fetch machine)
  rw [complete] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,
    nativeSourceCellPushInstruction,nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,
    nativeSourceCellCmpInstruction,nativeSourceCellRejectBranchInstruction,nativeSourceCellRejectJumpInstruction]⟩

theorem nativeSourceCell_mov_step_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellMovLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+1)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeSourceCellMovInstruction 2 machine) := by
  have fetched := fetch_nativeSourceCellMov loaded cs ip
  have decoded := nativeSourceCell_mov_decode ((fetch machine).drop 2)
  have complete : 0x89 :: 0xc6 :: (fetch machine).drop 2 = fetch machine := by
    calc
      0x89 :: 0xc6 :: (fetch machine).drop 2 =
          (fetch machine).take 2 ++ (fetch machine).drop 2 := by simp [fetched]
      _ = fetch machine := List.take_append_drop 2 (fetch machine)
  rw [complete] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,
    nativeSourceCellPushInstruction,nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,
    nativeSourceCellCmpInstruction,nativeSourceCellRejectBranchInstruction,nativeSourceCellRejectJumpInstruction]⟩

theorem nativeSourceCell_load_step_cpu {image : Image} {machine : State}
    {target : Nat}
    (loaded : NativeSourceCellLoadLoaded image machine target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeSourceCellLoadInstruction 4 machine) := by
  have fetched := fetch_nativeSourceCellLoad loaded cs ip
  have decoded := nativeSourceCell_load_decode ((fetch machine).drop 4)
  have complete : 0x8b :: 0x84 :: 0 :: 0 :: (fetch machine).drop 4 =
      fetch machine := by
    calc
      0x8b :: 0x84 :: 0 :: 0 :: (fetch machine).drop 4 =
          (fetch machine).take 4 ++ (fetch machine).drop 4 := by simp [fetched]
      _ = fetch machine := List.take_append_drop 4 (fetch machine)
  rw [complete] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,
    nativeSourceCellPushInstruction,nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,
    nativeSourceCellCmpInstruction,nativeSourceCellRejectBranchInstruction,nativeSourceCellRejectJumpInstruction]⟩

theorem nativeSourceCell_cmp_step_cpu {image : Image} {machine : State}
    {target : Nat} {head : Ptr}
    (loaded : NativeSourceCellCmpLoaded image machine target head)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+7)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false (nativeSourceCellCmpInstruction head) 3
        machine) := by
  have fetched := fetch_nativeSourceCellCmp loaded cs ip
  have decoded := nativeSourceCell_cmp_decode head ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,
    nativeSourceCellPushInstruction,nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,
    nativeSourceCellCmpInstruction,nativeSourceCellRejectBranchInstruction,nativeSourceCellRejectJumpInstruction]⟩

theorem nativeSourceCell_rejectBranch_step_cpu {image : Image} {machine : State}
    {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image machine target reject)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+10)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeSourceCellRejectBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeSourceCellRejectBranch loaded cs ip
  have decoded := nativeSourceCell_rejectBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,
    nativeSourceCellPushInstruction,nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,
    nativeSourceCellCmpInstruction,nativeSourceCellRejectBranchInstruction,nativeSourceCellRejectJumpInstruction]⟩

theorem nativeSourceCell_rejectJump_step_cpu {image : Image} {machine : State}
    {target reject : Nat}
    (loaded : NativeSourceCellRejectBranchLoaded image machine target reject)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+15)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (nativeSourceCellRejectJumpInstruction target reject) 3 machine) := by
  have fetched := fetch_nativeSourceCellRejectJump loaded cs ip
  have decoded := nativeSourceCell_rejectJump_decode target reject
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,
    nativeSourceCellPushInstruction,nativeSourceCellMovInstruction,nativeSourceCellLoadInstruction,
    nativeSourceCellCmpInstruction,nativeSourceCellRejectBranchInstruction,nativeSourceCellRejectJumpInstruction]⟩
end SlispCompiler.Correctness
