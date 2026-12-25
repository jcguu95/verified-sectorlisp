import SlispCompiler.Correctness.FullImageRegisterPushResources
import SlispCompiler.Correctness.FullImageExecutionPre
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- General register PUSH for the execution contract, without caller-specific
   DX/environment premises. Aided by Muse Spark and Codex. -/
theorem fullImage_register_push_execution_resources (register : Reg) (registerNe : register ≠ .sp) {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (covered : 2+childReserve ≤ reserve) :
    FullImageExecutionPre image semantic ((execute (.push (.reg register)) 1 st)) limit childReserve := by
  obtain ⟨sp,dx,si,cx,bx,bp,segments,flags,memory⟩ := fullImage_register_push_resources_frame register registerNe st
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) (st.regs register)
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : ((execute (.push (.reg register)) 1 st)).memory = stored.memory := memory
  have sameSegments : ((execute (.push (.reg register)) 1 st)).segments = stored.segments := segments
  have heap : MachineHeap ((execute (.push (.reg register)) 1 st)) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields ((execute (.push (.reg register)) 1 st)) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval ((execute (.push (.reg register)) 1 st)) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic ((execute (.push (.reg register)) 1 st)) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := st.regs register)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := st.regs register)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := st.regs register)
  have native : CodeBytesLoaded image ((execute (.push (.reg register)) 1 st)) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image ((execute (.push (.reg register)) 1 st)) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image ((execute (.push (.reg register)) 1 st)) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags)

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_register_push_execution_resources
