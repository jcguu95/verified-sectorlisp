import SlispCompiler.Correctness.FullImageEvalApplyPrefixCore
import SlispCompiler.Correctness.FullImageApplicationGcSource
import SlispCompiler.Correctness.FullImageFreshGcPrefix

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Full-image Apply input after the actual435 XCHG/POP/CALL. Runtime and
native code retain distinct segments; the CALL stores the real440 return.
This input post claims no execution of the Apply callee. -/
structure FullImageApplyEntryPost (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before out : State) (limit reserve : Nat) (function values environment : Ptr) (mark : Nat) : Prop where
  trace : ArchitectureCore.Steps 3 before out
  common : FullImageCallPre image semantic out limit reserve environment
  entry : out.ip = 334
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.eval.data.next function
  valuesWord : out.regs .si = encodePtr values
  valuesBound : PtrInHeap semantic.eval.data.next values
  savedMark : loadWord out .ss (out.regs .sp+2) = encodeCell mark
  savedEnvironment : loadWord out .ss (out.regs .sp+4) = encodePtr environment
  returnWord : loadWord out .ss (out.regs .sp) = 440
  stack : out.regs .sp = before.regs .sp
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat → offset.toNat+1 < 32768 →
    loadWord out .ss offset = loadWord before .ss offset

/-- The SAME actual prefix preserves complete runtime/spare and native/
patched executable bytes through its one stack store. Neither historical
unpatched-code nor a desired output representation is an input. -/
theorem fullCompile_eval_apply_prefix_entry {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {limit reserve mark : Nat}
    {function values environment : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (entry : before.ip = 435)
    (savedFunction : loadWord before .ss (before.regs .sp) = encodePtr function)
    (valuesWord : before.regs .ax = encodePtr values)
    (functionBound : PtrInHeap semantic.eval.data.next function)
    (valuesBound : PtrInHeap semantic.eval.data.next values)
    (savedMark : loadWord before .ss (before.regs .sp+2) = encodeCell mark)
    (savedEnvironment : loadWord before .ss (before.regs .sp+4) = encodePtr environment)
    (upper : (before.regs .sp).toNat+5 < 32768) :
    FullImageApplyEntryPost image semantic before (evalApplyPrep3 before) limit reserve function values environment mark := by
  have core := fullCompile_eval_apply_prefix_core compiled pre.runtimeWrites pre.codeSegment entry
  obtain ⟨ax,si,sp,di,dx,cx,bx,bp,segments,flags⟩ := eval_apply_prep_frame before
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 512 ≤ (before.regs .sp).toNat := by have := pre.room.lower;omega
  have layout : FullImageDataStackWordLayout before (before.regs .sp) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,lower,by omega⟩
  let stored := storeWord before .ss (before.regs .sp) 440
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by have := pre.room.spare;omega)
      (by intro symbol car cdr found;have := pre.room.atomic symbol car cdr found;omega)
  have memory : (evalApplyPrep3 before).memory = stored.memory := by rw [eval_apply_prep_memory entry];rfl
  have storedSegments : (evalApplyPrep3 before).segments = stored.segments := segments
  have heap : MachineHeap (evalApplyPrep3 before) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,memory,storedSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (evalApplyPrep3 before) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,memory,storedSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (evalApplyPrep3 before) :=
    ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation : RuntimeSpareRep semantic (evalApplyPrep3 before) limit :=
    runtime_spare_readonly_rep storedRep evaluation memory storedSegments
  have room : RuntimeStackRoom semantic (evalApplyPrep3 before) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];exact pre.room.lower
    · rw [sp];exact pre.room.upper
    · rw [sp];exact pre.room.spare
    · intro symbol car cdr found;rw [sp];exact pre.room.atomic symbol car cdr found
  have nativeStored : CodeBytesLoaded image stored := pre.nativeCode.fullImage_stack_store compiled ss (by omega)
  have runtimeStored : RuntimePatchesLoaded image stored := pre.runtimeWrites.fullImage_stack_store compiled ss (by omega)
  have patchedStored : PatchedRuntimeCodeLoaded image stored := pre.patchedRuntime.fullImage_stack_store compiled ss (by omega)
  have native : CodeBytesLoaded image (evalApplyPrep3 before) := by intro i byte selected;rw [memory];exact nativeStored i byte selected
  have runtime : RuntimePatchesLoaded image (evalApplyPrep3 before) := by intro offset byte selected;rw [memory];exact runtimeStored offset byte selected
  have patched : PatchedRuntimeCodeLoaded image (evalApplyPrep3 before) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [memory];exact loaded i inside⟩
  have common := fullImageCallPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags) dx
  have markNat : (before.regs .sp+2).toNat = (before.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat = 2 by rfl]
    have bound := (before.regs .sp).isLt;omega
  have environmentNat : (before.regs .sp+4).toNat = (before.regs .sp).toNat+4 := by
    simp only [BitVec.toNat_add,show (4 : Word).toNat = 4 by rfl]
    have bound := (before.regs .sp).isLt;omega
  have mark : loadWord (evalApplyPrep3 before) .ss ((evalApplyPrep3 before).regs .sp+2) = encodeCell mark := by
    rw [sp];exact (eval_apply_prep_caller_word entry ss lower (by omega)
      (by rw [markNat];omega) (by rw [markNat];omega)).trans savedMark
  have saved : loadWord (evalApplyPrep3 before) .ss ((evalApplyPrep3 before).regs .sp+4) = encodePtr environment := by
    rw [sp];exact (eval_apply_prep_caller_word entry ss lower (by omega)
      (by rw [environmentNat];omega) (by rw [environmentNat];omega)).trans savedEnvironment
  exact ⟨core.1,common,core.2,ax.trans savedFunction,functionBound,si.trans valuesWord,valuesBound,
    mark,saved,eval_apply_prep_return entry,sp,fun offset above bounded => eval_apply_prep_caller_word entry ss lower (by omega) above bounded⟩

end SlispCompiler.Correctness
