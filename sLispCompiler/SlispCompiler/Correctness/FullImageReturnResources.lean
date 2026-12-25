import SlispCompiler.Correctness.FullImageConsPatchResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual RET SP increase preserves every source/heap/namespace/code
resource and stack separation under explicit unwrapped upper room. -/
theorem FullImageCallPre.return_control {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat} {environment : Ptr}
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (memoryEq : final.memory = before.memory) (segmentsEq : final.segments = before.segments)
    (registersEq : final.regs=(SectorLisp.X86.setReg before .sp (before.regs .sp+2)).regs)
    (upper : (before.regs .sp).toNat+3<32768) (directionEq : final.flags.direction = before.flags.direction) :
    FullImageCallPre image semantic final limit reserve environment := by
  have cx : final.regs .cx=before.regs .cx := by rw [registersEq];rfl
  have bp : final.regs .bp=before.regs .bp := by rw [registersEq];rfl
  have bx : final.regs .bx=before.regs .bx := by rw [registersEq];rfl
  have dx : final.regs .dx=before.regs .dx := by rw [registersEq];rfl
  have sp : (final.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [registersEq]
    change (before.regs .sp+2).toNat=(before.regs .sp).toNat+2
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have heap : MachineHeap final semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segmentsEq .ds).trans pre.representation.runtime.evaluation.heap.ds,
      pre.representation.runtime.evaluation.heap.capacity,cx.trans pre.representation.runtime.evaluation.heap.frontier,
      pre.representation.runtime.evaluation.heap.domain,pre.representation.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memoryEq,segmentsEq] using pre.representation.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields final semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memoryEq,segmentsEq] using pre.representation.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval final :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep pre.representation evaluation memoryEq segmentsEq
  have room : RuntimeStackRoom semantic final limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have := pre.room.lower;omega
    · rw [sp];omega
    · rw [sp];have := pre.room.spare;omega
    · intro symbol car cdr found;rw [sp];have := pre.room.atomic symbol car cdr found;omega
  have native : CodeBytesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.nativeCode i byte member
  have runtime : RuntimePatchesLoaded image final := by
    intro i byte member;rw [memoryEq];exact pre.runtimeWrites i byte member
  have patched : PatchedRuntimeCodeLoaded image final := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,by intro i inside;rw [memoryEq];exact loaded i inside⟩
  exact fullImageCallPre_control_frame pre representation room native runtime patched segmentsEq bx
    directionEq dx

end SlispCompiler.Correctness
