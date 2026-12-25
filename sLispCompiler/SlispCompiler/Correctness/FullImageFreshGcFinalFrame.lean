import SlispCompiler.Correctness.FullImageFreshGcFinalResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
set_option profiler true

private theorem consAdjust_registers (st : State) (reg : Reg) :
    (gcAdjust3 (cons6 st)).regs reg = match reg with
      | .ax => st.regs .cx-st.regs .si+st.regs .dx
      | .cx => st.regs .cx+4
      | .di => st.regs .ax
      | .sp => st.regs .sp+4
      | _ => st.regs reg := by
  cases reg <;> simp [gc_adjust_regs,cons6_regs,BitVec.add_assoc]

private theorem cons_segments (st : State) : (cons6 st).segments = st.segments := rfl

/-- Native guard routing has no register effect; the actual POP/CALL, Cons and
adjustment actions determine the complete final register formula. -/
theorem fullImageGcFinishAdjusted_registers (machine : State) (target : Nat) (reg : Reg) :
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip machine target))).regs reg =
      match reg with
      | .ax => machine.regs .cx - machine.regs .si + machine.regs .dx
      | .cx => machine.regs .cx + 4
      | .di => machine.regs .ax
      | .sp => machine.regs .sp + 4
      | _ => machine.regs reg := by
  rw [consAdjust_registers]
  have regs := fullImageGcFinishConsFrame_registers machine target
  simp only [regs]
  cases reg <;> simp [gc_finish_entry_regs]


/-- The native finish and both returns preserve every segment identity. -/
theorem fullImageGcFinishAdjusted_segments (machine : State) (target : Nat) :
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip machine target))).segments =
      machine.segments := by
  rw [gc_adjust_segments]
  rw [cons_segments,fullImageGcFinishConsFrame_segments]
  rfl

private theorem heapBranch_direction (machine : State) :
    (RuntimeCore.execute false nativeConsHeapBranchInstruction 2 machine).flags.direction =
      machine.flags.direction := by
  cases carry : machine.flags.carry <;> cases zero : machine.flags.zero <;>
    simp [nativeConsHeapBranchInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,carry,zero]

/-- Each guard uses its condition-specific frame; comparisons preserve DF. -/
theorem fullImageGcFinishConsFrame_direction (machine : State) (target : Nat) :
    (fullImageGcFinishConsAfterHeapSkip machine target).flags.direction =
      (gcFinish2 machine).flags.direction := by
  have skip : ∀ st, (RuntimeCore.execute false nativeConsGuardSkipInstruction 3 st).flags.direction =
      st.flags.direction := fun _ => rfl
  have cmp : ∀ st, (RuntimeCore.execute false nativeConsCmpInstruction 4 st).flags.direction =
      st.flags.direction := fun _ => rfl
  have heapCmp : ∀ st, (RuntimeCore.execute false nativeConsHeapCmpInstruction 4 st).flags.direction =
      st.flags.direction := fun _ => rfl
  have branch : ∀ st, (RuntimeCore.execute false nativeConsGuardBranchInstruction 2 st).flags.direction =
      st.flags.direction := fun st => congrArg Flags.direction (nativeCons_guardBranch_flags st)
  rw [fullImageGcFinishConsAfterHeapSkip,skip,
    fullImageGcFinishConsAfterHeapBranch,heapBranch_direction,
    fullImageGcFinishConsAfterHeapCmp,heapCmp,
    fullImageGcFinishConsAfterGuardSkip,skip,
    fullImageGcFinishConsAfterGuardBranch,branch,
    fullImageGcFinishConsAfterCmp,cmp]
  rfl

/-- Allocation, arithmetic adjustment and both returns preserve DF. -/
theorem fullImageGcFinishAdjusted_direction (machine : State) (target : Nat) :
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip machine target))).flags.direction =
      machine.flags.direction := by
  have adjust : ∀ st, (gcAdjust3 st).flags.direction = st.flags.direction := fun _ => rfl
  have cons : ∀ st, (cons6 st).flags.direction = st.flags.direction := fun _ => rfl
  rw [adjust,cons,fullImageGcFinishConsFrame_direction]
  rfl

/-- The protected part of the cdr child's caller frame survives the actual
finish, including the native branches and final adjustment. -/
theorem FullImageGcRecursivePost.finishAdjusted_protected
    {image : Image} {child afterCdr : State} {h : Heap}
    {mark base next outNext count target : Nat} {root : Ptr}
    (post : FullImageGcRecursivePost image child afterCdr h mark base
      next outNext count root) :
    (∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → reg ≠ .cx →
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).regs reg =
        child.regs reg) ∧
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).segments =
      child.segments ∧
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))).flags.direction =
      child.flags.direction := by
  refine ⟨?_,(fullImageGcFinishAdjusted_segments afterCdr target).trans post.segments,
    (fullImageGcFinishAdjusted_direction afterCdr target).trans post.direction⟩
  intro reg notAx notDi notSp notCx
  rw [fullImageGcFinishAdjusted_registers]
  cases reg <;> first
    | exact False.elim (notAx rfl)
    | exact False.elim (notDi rfl)
    | exact False.elim (notSp rfl)
    | exact False.elim (notCx rfl)
    | exact post.registers _ (by decide) (by decide) (by decide) (by decide)

#print axioms SlispCompiler.Correctness.fullImageGcFinishAdjusted_registers
#print axioms SlispCompiler.Correctness.fullImageGcFinishAdjusted_segments
#print axioms SlispCompiler.Correctness.fullImageGcFinishAdjusted_direction
#print axioms SlispCompiler.Correctness.FullImageGcRecursivePost.finishAdjusted_protected
end SlispCompiler.Correctness
