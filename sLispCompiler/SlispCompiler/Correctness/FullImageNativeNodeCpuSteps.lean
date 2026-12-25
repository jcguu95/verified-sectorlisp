import SlispCompiler.Correctness.FullImageNativeNodeRoutesEvents
import SectorLisp.X86.BiosExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- A recognized base decode cannot be an INT/IRET fallback. -/
theorem fullImage_native_base_decode_cpu {bytes : List Nat} {instruction : RuntimeCore.Instruction} {length : Nat}
    (decoded : ArchitectureCore.decode bytes=some (.base instruction,length)) :
    RuntimeCore.decode bytes=some (instruction,length) := by
  cases original : RuntimeCore.decode bytes with
  | none =>
    simp only [ArchitectureCore.decode,original] at decoded
    split at decoded <;> simp_all
  | some pair =>
    rcases pair with ⟨actual,actualLength⟩
    simp_all [ArchitectureCore.decode]


theorem nativeDispatchNode_cmp_step_cpu {image : Image} {machine : State}
    {pivot target : Nat}
    (loaded : NativeDispatchNodeCmpLoaded image machine pivot target)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false (nativeDispatchNodeCmpInstruction pivot) 3
        machine) := by
  have fetched := fetch_nativeDispatchNodeCmp loaded cs ip
  have decoded := nativeDispatchNode_cmp_decode pivot ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchNode_equalBranch_step_cpu {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+3)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualBranchInstruction 2
        machine) := by
  have fetched := fetch_nativeDispatchNodeEqualBranch loaded cs ip
  have decoded := nativeDispatchRoot_equalBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchNode_equalSkip_step_cpu {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+5)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootEqualSkipInstruction 3
        machine) := by
  have fetched := fetch_nativeDispatchNodeEqualSkip loaded cs ip
  have decoded := nativeDispatchRoot_equalSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchNode_equalJump_step_cpu {image : Image} {machine : State}
    {node target branchTarget : Nat}
    (loaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+8)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootEqualJumpInstruction target branchTarget) 3
        machine) := by
  have fetched := fetch_nativeDispatchNodeEqualJump loaded cs ip
  have decoded := nativeDispatchRoot_equalJump_decode target branchTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchRoot_belowBranch_step_cpu {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+11)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 machine) := by
  have fetched := fetch_nativeDispatchRootBelowBranch loaded cs ip
  have decoded := nativeCons_label6_guardBranch_decode ((fetch machine).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchRoot_belowSkip_step_cpu {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+13)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false nativeDispatchRootBelowSkipInstruction 3 machine) := by
  have fetched := fetch_nativeDispatchRootBelowSkip loaded cs ip
  have decoded := nativeDispatchRoot_belowSkip_decode ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchRoot_belowLeftJump_step_cpu {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+16)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootBelowLeftJumpInstruction target leftTarget) 3 machine) := by
  have fetched := fetch_nativeDispatchRootBelowLeftJump loaded cs ip
  have decoded := nativeDispatchRoot_belowLeftJump_decode target leftTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchRoot_rightJump_step_cpu {image : Image} {machine : State}
    {target leftTarget rightTarget : Nat}
    (loaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 (target+19)) :
    RuntimeCore.Step machine
      (RuntimeCore.execute false
        (nativeDispatchRootRightJumpInstruction target rightTarget) 3 machine) := by
  have fetched := fetch_nativeDispatchRootRightJump loaded cs ip
  have decoded := nativeDispatchRoot_rightJump_decode target rightTarget
    ((fetch machine).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [RuntimeCore.stepWithAuxiliary,cpuDecoded,nativeDispatchRootEqualBranchInstruction,nativeConsGuardBranchInstruction,SectorLisp.X86.signedByte]⟩

theorem nativeDispatchNode_route_cpu {image : Image} {machine : State}
    {node target branchTarget leftTarget rightTarget : Nat}
    (prefixLoaded : NativeDispatchNodePrefixLoaded image machine
      node target branchTarget)
    (routeLoaded : NativeDispatchRootBelowRightLoaded image machine
      target leftTarget rightTarget)
    (cs : machine.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (ip : machine.ip = BitVec.ofNat 16 target)
    (targetBound : target+22 ≤ 65536) :
    RuntimeCore.Step machine (nativeDispatchNodeAfterCmp node machine) ∧
    RuntimeCore.Step (nativeDispatchNodeAfterCmp node machine)
      (nativeDispatchNodeAfterEqualBranch node machine) ∧
    (machine.regs .ax = BitVec.ofNat 16 (32768+4*node) →
      RuntimeCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualJump node target branchTarget machine) ∧
      (nativeDispatchNodeAfterEqualJump node target branchTarget machine).ip =
        BitVec.ofNat 16 branchTarget) ∧
    ((machine.regs .ax).toNat <
        (BitVec.ofNat 16 (32768+4*node)).toNat →
      RuntimeCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualSkip node machine) ∧
      RuntimeCore.Step (nativeDispatchNodeAfterEqualSkip node machine)
        (nativeDispatchNodeAfterBelowBranch node machine) ∧
      RuntimeCore.Step (nativeDispatchNodeAfterBelowBranch node machine)
        (nativeDispatchNodeAfterLeftJump node target leftTarget machine) ∧
      (nativeDispatchNodeAfterLeftJump node target leftTarget machine).ip =
        BitVec.ofNat 16 leftTarget) ∧
    ((BitVec.ofNat 16 (32768+4*node)).toNat <
        (machine.regs .ax).toNat →
      RuntimeCore.Step (nativeDispatchNodeAfterEqualBranch node machine)
        (nativeDispatchNodeAfterEqualSkip node machine) ∧
      RuntimeCore.Step (nativeDispatchNodeAfterEqualSkip node machine)
        (nativeDispatchNodeAfterBelowBranch node machine) ∧
      RuntimeCore.Step (nativeDispatchNodeAfterBelowBranch node machine)
        (nativeDispatchNodeAfterBelowSkip node machine) ∧
      RuntimeCore.Step (nativeDispatchNodeAfterBelowSkip node machine)
        (nativeDispatchNodeAfterRightJump node target rightTarget machine) ∧
      (nativeDispatchNodeAfterRightJump node target rightTarget machine).ip =
        BitVec.ofNat 16 rightTarget) := by
  have cmpStep : RuntimeCore.Step machine
      (nativeDispatchNodeAfterCmp node machine) :=
    nativeDispatchNode_cmp_step_cpu prefixLoaded.cmp cs ip
  have cmpIp : (nativeDispatchNodeAfterCmp node machine).ip =
      BitVec.ofNat 16 (target+3) := by
    rw [nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_ip,ip]
    simp [BitVec.ofNat_add_ofNat]
  have prefixCmp : NativeDispatchNodePrefixLoaded image
      (nativeDispatchNodeAfterCmp node machine) node target branchTarget :=
    prefixLoaded.memory_frame (nativeDispatchNode_cmp_memory node machine)
  have csCmp : (nativeDispatchNodeAfterCmp node machine).segments .cs =
      BitVec.ofNat 16 image.executionSegment := by
    rw [nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_segments]
    exact cs
  have branchStep : RuntimeCore.Step
      (nativeDispatchNodeAfterCmp node machine)
      (nativeDispatchNodeAfterEqualBranch node machine) := by
    exact nativeDispatchNode_equalBranch_step_cpu prefixCmp csCmp cmpIp
  refine ⟨cmpStep,branchStep,?_,?_,?_⟩
  · intro equal
    have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero = true :=
      (nativeDispatchNode_cmp_zero node machine).2 equal
    have branchIp := nativeDispatchRoot_equalBranch_ip_of_zero cmpIp zero
    have prefixBranch : NativeDispatchNodePrefixLoaded image
        (nativeDispatchNodeAfterEqualBranch node machine)
        node target branchTarget := by
      apply prefixCmp.memory_frame
      exact nativeDispatchRoot_equalBranch_memory _
    have csBranch : (nativeDispatchNodeAfterEqualBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_segments]
      exact csCmp
    have jumpStep := nativeDispatchNode_equalJump_step_cpu
      prefixBranch csBranch branchIp
    refine ⟨jumpStep,?_⟩
    exact nativeDispatchRoot_equalJump_ip (by omega) branchIp
  · intro less
    have notEqual : machine.regs .ax ≠ BitVec.ofNat 16 (32768+4*node) := by
      intro equal
      rw [equal] at less
      omega
    have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero = false := by
      cases value : (nativeDispatchNodeAfterCmp node machine).flags.zero with
      | false => rfl
      | true => exact False.elim (notEqual
          ((nativeDispatchNode_cmp_zero node machine).1 value))
    have branchIp := nativeDispatchRoot_equalBranch_ip_of_not_zero cmpIp zero
    have prefixBranch := prefixCmp.memory_frame
      (nativeDispatchRoot_equalBranch_memory
        (nativeDispatchNodeAfterCmp node machine))
    have csBranch : (nativeDispatchNodeAfterEqualBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_segments]
      exact csCmp
    have skipStep := nativeDispatchNode_equalSkip_step_cpu
      prefixBranch csBranch branchIp
    have skipIp := nativeDispatchRoot_equalSkip_ip branchIp
    have routeSkip : NativeDispatchRootBelowRightLoaded image
        (nativeDispatchNodeAfterEqualSkip node machine)
        target leftTarget rightTarget := by
      apply routeLoaded.memory_frame
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_memory,
        nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
        nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]
    have csSkip : (nativeDispatchNodeAfterEqualSkip node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_segments]
      exact csBranch
    have belowStep := nativeDispatchRoot_belowBranch_step_cpu routeSkip csSkip skipIp
    have carry : (nativeDispatchNodeAfterCmp node machine).flags.carry = true :=
      (nativeDispatchNode_cmp_carry node machine).2 less
    have carrySkip : (nativeDispatchNodeAfterEqualSkip node machine).flags.carry =
        true := by
      rw [nativeDispatchNodeAfterEqualSkip]
      change (nativeDispatchNodeAfterEqualBranch node machine).flags.carry = true
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_flags]
      exact carry
    have belowIp := nativeDispatchRoot_belowBranch_ip_of_carry skipIp carrySkip
    have routeBelow := routeSkip.memory_frame
      (nativeCons_guardBranch_memory
        (nativeDispatchNodeAfterEqualSkip node machine))
    have csBelow : (nativeDispatchNodeAfterBelowBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_segments]
      exact csSkip
    have leftStep := nativeDispatchRoot_belowLeftJump_step_cpu
      routeBelow csBelow belowIp
    refine ⟨skipStep,belowStep,leftStep,?_⟩
    exact nativeDispatchRoot_belowLeftJump_ip (by omega) belowIp
  · intro greater
    have notEqual : machine.regs .ax ≠ BitVec.ofNat 16 (32768+4*node) := by
      intro equal
      rw [equal] at greater
      omega
    have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero = false := by
      cases value : (nativeDispatchNodeAfterCmp node machine).flags.zero with
      | false => rfl
      | true => exact False.elim (notEqual
          ((nativeDispatchNode_cmp_zero node machine).1 value))
    have branchIp := nativeDispatchRoot_equalBranch_ip_of_not_zero cmpIp zero
    have prefixBranch := prefixCmp.memory_frame
      (nativeDispatchRoot_equalBranch_memory
        (nativeDispatchNodeAfterCmp node machine))
    have csBranch : (nativeDispatchNodeAfterEqualBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_segments]
      exact csCmp
    have skipStep := nativeDispatchNode_equalSkip_step_cpu
      prefixBranch csBranch branchIp
    have skipIp := nativeDispatchRoot_equalSkip_ip branchIp
    have routeSkip : NativeDispatchRootBelowRightLoaded image
        (nativeDispatchNodeAfterEqualSkip node machine)
        target leftTarget rightTarget := by
      apply routeLoaded.memory_frame
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_memory,
        nativeDispatchNodeAfterEqualBranch,nativeDispatchRoot_equalBranch_memory,
        nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_memory]
    have csSkip : (nativeDispatchNodeAfterEqualSkip node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterEqualSkip,nativeDispatchRoot_equalSkip_segments]
      exact csBranch
    have belowStep := nativeDispatchRoot_belowBranch_step_cpu routeSkip csSkip skipIp
    have notCarryCmp :
        (nativeDispatchNodeAfterCmp node machine).flags.carry = false := by
      cases carry : (nativeDispatchNodeAfterCmp node machine).flags.carry with
      | false => rfl
      | true =>
        have less := (nativeDispatchNode_cmp_carry node machine).1 carry
        omega
    have notCarrySkip :
        (nativeDispatchNodeAfterEqualSkip node machine).flags.carry = false := by
      rw [nativeDispatchNodeAfterEqualSkip]
      change (nativeDispatchNodeAfterEqualBranch node machine).flags.carry = false
      rw [nativeDispatchNodeAfterEqualBranch,
        nativeDispatchRoot_equalBranch_flags]
      exact notCarryCmp
    have belowIp :=
      nativeDispatchRoot_belowBranch_ip_of_not_carry skipIp notCarrySkip
    have routeBelow := routeSkip.memory_frame
      (nativeCons_guardBranch_memory
        (nativeDispatchNodeAfterEqualSkip node machine))
    have csBelow : (nativeDispatchNodeAfterBelowBranch node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterBelowBranch,nativeCons_guardBranch_segments]
      exact csSkip
    have belowSkipStep := nativeDispatchRoot_belowSkip_step_cpu
      routeBelow csBelow belowIp
    have belowSkipIp := nativeDispatchRoot_belowSkip_ip belowIp
    have routeFinal := routeBelow.memory_frame
      (nativeDispatchRoot_belowSkip_memory
        (nativeDispatchNodeAfterBelowBranch node machine))
    have csFinal : (nativeDispatchNodeAfterBelowSkip node machine).segments .cs =
        BitVec.ofNat 16 image.executionSegment := by
      rw [nativeDispatchNodeAfterBelowSkip,
        nativeDispatchRoot_belowSkip_segments]
      exact csBelow
    have rightStep := nativeDispatchRoot_rightJump_step_cpu
      routeFinal csFinal belowSkipIp
    refine ⟨skipStep,belowStep,belowSkipStep,rightStep,?_⟩
    exact nativeDispatchRoot_rightJump_ip (by omega) belowSkipIp


end SlispCompiler.Correctness
