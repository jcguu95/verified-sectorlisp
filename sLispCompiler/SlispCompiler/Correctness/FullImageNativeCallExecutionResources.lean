import SlispCompiler.Correctness.FullImageNativeCallResources
import SlispCompiler.Correctness.FullImageExecutionControlFrame
/- Genuine near CALL charges the original reserve without imposing a DX role.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_native_call_execution_common (displacement : SectorLisp.X86.Word) {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : State} {limit reserve childReserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (covered : 2+childReserve ≤ reserve) :
    FullImageExecutionPre image semantic (fullImageRamNearCallArch displacement st) limit childReserve := by
  have sp : (fullImageRamNearCallArch displacement st).regs .sp=st.regs .sp-2 := rfl
  have cx : (fullImageRamNearCallArch displacement st).regs .cx=st.regs .cx := rfl
  have bx : (fullImageRamNearCallArch displacement st).regs .bx=st.regs .bx := rfl
  have bp : (fullImageRamNearCallArch displacement st).regs .bp=st.regs .bp := rfl
  have segments : (fullImageRamNearCallArch displacement st).segments=st.segments := rfl
  have flags : (fullImageRamNearCallArch displacement st).flags=st.flags := rfl
  have memory : (fullImageRamNearCallArch displacement st).memory=(storeWord st .ss (st.regs .sp-2) (st.ip+3)).memory := rfl
  have ss : st.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) := {
    ds := pre.representation.runtime.evaluation.heap.ds,ss := ss,
    lower := by rw [offset];have := pre.room.lower;omega,
    upper := by rw [offset];have := pre.room.upper;omega }
  let stored := storeWord st .ss (st.regs .sp-2) ((st.ip+3))
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout (by rw [offset];have := pre.room.spare;omega)
      (by intro symbol car cdr found;rw [offset];have := pre.room.atomic symbol car cdr found;omega)
  have sameMemory : (fullImageRamNearCallArch displacement st).memory = stored.memory := memory
  have sameSegments : (fullImageRamNearCallArch displacement st).segments = stored.segments := segments
  have heap : MachineHeap (fullImageRamNearCallArch displacement st) semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans storedRep.runtime.evaluation.heap.ds,
      storedRep.runtime.evaluation.heap.capacity,cx.trans storedRep.runtime.evaluation.heap.frontier,
      storedRep.runtime.evaluation.heap.domain,storedRep.runtime.evaluation.heap.children,?_⟩
    intro address car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.heap.encoded address car cdr found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields (fullImageRamNearCallArch displacement st) semantic.eval.data.next := by
    intro symbol car cdr found
    simpa only [MachineCell,loadWord,sameMemory,sameSegments] using storedRep.runtime.evaluation.atomic symbol car cdr found
  have evaluation : EvalMemoryRep semantic.eval (fullImageRamNearCallArch displacement st) := ⟨heap,atomic,bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation sameMemory sameSegments
  have room : RuntimeStackRoom semantic (fullImageRamNearCallArch displacement st) limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := (st.ip+3))
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := (st.ip+3))
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := (st.ip+3))
  have native : CodeBytesLoaded image (fullImageRamNearCallArch displacement st) := by intro i byte member;rw [sameMemory];exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image (fullImageRamNearCallArch displacement st) := by intro i byte member;rw [sameMemory];exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image (fullImageRamNearCallArch displacement st) := by
    obtain ⟨bytes,members,loaded⟩ := patchedStored
    exact ⟨bytes,members,by intro i inside;rw [sameMemory];exact loaded i inside⟩
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched segments bx
    (congrArg (fun f => f.direction) flags)


theorem fullImage_native_call_execution_data (displacement : SectorLisp.X86.Word) {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : SectorLisp.X86.State} {limit reserve childReserve : Nat}
    (compiled : Full.compile text=.ok image) (pre : FullImageExecutionPre image semantic st limit reserve)
    (covered : 2+childReserve≤reserve) (dataFloor : 4098≤512+reserve)
    (data : DataBytesLoaded image st) : DataBytesLoaded image (fullImageRamNearCallArch displacement st) := by
  have ss : st.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by have := pre.room.lower;omega)
  have layout : FullImageDataStackWordLayout st (st.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,
      by rw [offset];have := pre.room.upper;omega⟩
  have floor : 4096≤(st.regs .sp-2).toNat := by rw [offset];have := pre.room.lower;omega
  have stored := data.fullImage_stack_store compiled layout floor (value:=st.ip+3)
  intro i byte member
  have memory : (fullImageRamNearCallArch displacement st).memory=(storeWord st .ss (st.regs .sp-2) (st.ip+3)).memory := rfl
  rw [memory]
  exact stored i byte member

end SlispCompiler.Correctness
