import SlispCompiler.Correctness.FullImageNativeNodeCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_native_node_equaljump_frame (node site target : Nat) (before : ArchitecturalState) :
    nativeDispatchNodeAfterEqualJump node site target before =
      SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before)
        (nativeDispatchNodeAfterEqualJump node site target before).ip := by
  cases zero : (nativeDispatchNodeAfterCmp node before).flags.zero <;>
    cases carry : (nativeDispatchNodeAfterCmp node before).flags.carry <;>
    simp [nativeDispatchNodeAfterEqualJump,nativeDispatchNodeAfterLeftJump,
      nativeDispatchNodeAfterRightJump,nativeDispatchNodeAfterEqualBranch,nativeDispatchNodeAfterEqualSkip,
      nativeDispatchNodeAfterBelowBranch,nativeDispatchNodeAfterBelowSkip,
      nativeDispatchRootEqualBranchInstruction,nativeDispatchRootEqualSkipInstruction,nativeDispatchRootEqualJumpInstruction,
      nativeConsGuardBranchInstruction,nativeDispatchRootBelowSkipInstruction,nativeDispatchRootBelowLeftJumpInstruction,nativeDispatchRootRightJumpInstruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero,carry]

theorem fullImage_native_node_leftjump_frame (node site target : Nat) (before : ArchitecturalState) :
    nativeDispatchNodeAfterLeftJump node site target before =
      SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before)
        (nativeDispatchNodeAfterLeftJump node site target before).ip := by
  cases zero : (nativeDispatchNodeAfterCmp node before).flags.zero <;>
    cases carry : (nativeDispatchNodeAfterCmp node before).flags.carry <;>
    simp [nativeDispatchNodeAfterEqualJump,nativeDispatchNodeAfterLeftJump,
      nativeDispatchNodeAfterRightJump,nativeDispatchNodeAfterEqualBranch,nativeDispatchNodeAfterEqualSkip,
      nativeDispatchNodeAfterBelowBranch,nativeDispatchNodeAfterBelowSkip,
      nativeDispatchRootEqualBranchInstruction,nativeDispatchRootEqualSkipInstruction,nativeDispatchRootEqualJumpInstruction,
      nativeConsGuardBranchInstruction,nativeDispatchRootBelowSkipInstruction,nativeDispatchRootBelowLeftJumpInstruction,nativeDispatchRootRightJumpInstruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero,carry]

theorem fullImage_native_node_rightjump_frame (node site target : Nat) (before : ArchitecturalState) :
    nativeDispatchNodeAfterRightJump node site target before =
      SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before)
        (nativeDispatchNodeAfterRightJump node site target before).ip := by
  cases zero : (nativeDispatchNodeAfterCmp node before).flags.zero <;>
    cases carry : (nativeDispatchNodeAfterCmp node before).flags.carry <;>
    simp [nativeDispatchNodeAfterEqualJump,nativeDispatchNodeAfterLeftJump,
      nativeDispatchNodeAfterRightJump,nativeDispatchNodeAfterEqualBranch,nativeDispatchNodeAfterEqualSkip,
      nativeDispatchNodeAfterBelowBranch,nativeDispatchNodeAfterBelowSkip,
      nativeDispatchRootEqualBranchInstruction,nativeDispatchRootEqualSkipInstruction,nativeDispatchRootEqualJumpInstruction,
      nativeConsGuardBranchInstruction,nativeDispatchRootBelowSkipInstruction,nativeDispatchRootBelowLeftJumpInstruction,nativeDispatchRootRightJumpInstruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero,carry]

/-- All AX words select the genuine3/5/6-step CPU route with actual
compiler RAM decoder evidence,retaining the exact event-route endpoint. -/
theorem fullImage_native_node_cpu_routes {image : Image} {before : ArchitecturalState} {node site body left right : Nat}
    (block : NativeDispatchNodePrefixLoaded image before node site body)
    (route : NativeDispatchRootBelowRightLoaded image before site left right)
    (cs : before.segments .cs=BitVec.ofNat 16 image.executionSegment) (bound : site+22≤65536)
    (entry : before.ip=BitVec.ofNat 16 site) :
    SectorLisp.X86.RuntimeCore.Steps (fullImageNativeNodeCount node before) before
      (SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before) (BitVec.ofNat 16 (fullImageNativeNodeTarget node body left right before))) := by
  obtain ⟨cmp,branch,equalRoute,leftRoute,rightRoute⟩ := nativeDispatchNode_route_cpu block route cs entry bound
  by_cases same : before.regs .ax=BitVec.ofNat 16 (32768+4*node)
  · obtain ⟨jump,ip⟩ := equalRoute same
    have zero := (nativeDispatchNode_cmp_zero node before).mpr same
    change (nativeDispatchNodeAfterCmp node before).flags.zero=true at zero
    have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before (nativeDispatchNodeAfterEqualJump node site body before) := .succ cmp (.succ branch (.succ jump (.zero _)))
    rw [fullImage_native_node_equaljump_frame,ip] at cpu
    simpa only [fullImageNativeNodeCount,fullImageNativeNodeTarget,zero,ite_true] using cpu
  · have zero : (nativeDispatchNodeAfterCmp node before).flags.zero=false := by
      cases flag : (nativeDispatchNodeAfterCmp node before).flags.zero
      · rfl
      · exact False.elim (same ((nativeDispatchNode_cmp_zero node before).mp flag))
    by_cases less : (before.regs .ax).toNat<(BitVec.ofNat 16 (32768+4*node)).toNat
    · obtain ⟨skip,below,jump,ip⟩ := leftRoute less
      have carry := (nativeDispatchNode_cmp_carry node before).mpr less
      change (nativeDispatchNodeAfterCmp node before).flags.carry=true at carry
      have cpu : SectorLisp.X86.RuntimeCore.Steps 5 before (nativeDispatchNodeAfterLeftJump node site left before) := .succ cmp (.succ branch (.succ skip (.succ below (.succ jump (.zero _)))))
      rw [fullImage_native_node_leftjump_frame,ip] at cpu
      simpa only [fullImageNativeNodeCount,fullImageNativeNodeTarget,zero,carry,Bool.false_eq_true,ite_false,ite_true] using cpu
    · have greater : (BitVec.ofNat 16 (32768+4*node)).toNat<(before.regs .ax).toNat := by
        have unequal : (before.regs .ax).toNat≠(BitVec.ofNat 16 (32768+4*node)).toNat := by intro equal;exact same (BitVec.eq_of_toNat_eq equal)
        omega
      obtain ⟨skip,below,belowSkip,jump,ip⟩ := rightRoute greater
      have carry : (nativeDispatchNodeAfterCmp node before).flags.carry=false := by
        cases flag : (nativeDispatchNodeAfterCmp node before).flags.carry
        · rfl
        · exact False.elim (less ((nativeDispatchNode_cmp_carry node before).mp flag))
      have cpu : SectorLisp.X86.RuntimeCore.Steps 6 before (nativeDispatchNodeAfterRightJump node site right before) := .succ cmp (.succ branch (.succ skip (.succ below (.succ belowSkip (.succ jump (.zero _))))))
      rw [fullImage_native_node_rightjump_frame,ip] at cpu
      simpa only [fullImageNativeNodeCount,fullImageNativeNodeTarget,zero,carry,Bool.false_eq_true,ite_false] using cpu

end SlispCompiler.Correctness
