import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueCrlf
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Transport the genuine cache/CALL using the original source resources.
Aided by Muse Spark and Codex. -/

def fullImageKeyboardCachedSemantic (semantic : RuntimeEvalState) (value : Word) : RuntimeEvalState :=
  {semantic with eval := {semantic.eval with cache := value}}

/-- MOV BP,AX updates the represented source cache while retaining the whole
heap, namespace, spare interval and original stack reserve. -/
theorem fullImage_getToken_keyboard_cached_common {image : Image} {semantic : RuntimeEvalState}
    {before : State} {limit reserve : Nat} (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic (before.regs .ax))
      (fullImageGetTokenKeyboardCached before) limit reserve := by
  let out := fullImageGetTokenKeyboardCached before
  let semanticOut := fullImageKeyboardCachedSemantic semantic (before.regs .ax)
  have memory : out.memory = before.memory := rfl
  have segments : out.segments = before.segments := rfl
  have cx : out.regs .cx = before.regs .cx := rfl
  have sp : out.regs .sp = before.regs .sp := rfl
  have cache : out.regs .bp = semanticOut.eval.cache := rfl
  have old := pre.representation.runtime.evaluation
  have heap : MachineHeap out semanticOut.eval.data.heap semanticOut.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans old.heap.ds, old.heap.capacity,
      cx.trans old.heap.frontier, old.heap.domain, old.heap.children, ?_⟩
    intro a p q found
    simpa only [MachineCell, loadWord, memory, segments] using old.heap.encoded a p q found
  have atomic : AtomicFieldsRep semanticOut.eval.atomicFields out semanticOut.eval.data.next := by
    change AtomicFieldsRep semantic.eval.atomicFields out semantic.eval.data.next
    intro symbol p q found
    simpa only [MachineCell, loadWord, memory, segments] using old.atomic symbol p q found
  have symbols : SymbolScanRep out 0 semanticOut.records semanticOut.finish := by
    apply symbol_scan_frame pre.representation.runtime.symbols
    intro offset bound
    rw [memory, segments]
  have spare := reader_spare_readonly_frame pre.representation.spare memory segments
  have representation : RuntimeSpareRep semanticOut out limit := ⟨⟨⟨heap, atomic, cache⟩, symbols⟩, spare⟩
  have room : RuntimeStackRoom semanticOut out limit reserve := by
    constructor
    · rw [sp]; exact pre.room.lower
    · rw [sp]; exact pre.room.upper
    · rw [sp]; exact pre.room.spare
    · intro symbol p q found
      rw [sp]; exact pre.room.atomic symbol p q found
  exact ⟨representation, room, pre.nativeCode, pre.runtimeWrites, pre.patchedRuntime,
    pre.codeSegment, pre.dataSegment, pre.stackSegment, pre.extraSegment, pre.bx, pre.direction⟩

/-- The genuine native near CALL charges two bytes from the original reserve.
All full-image representations survive its actual return-word store. -/
theorem fullImage_getToken_raw_call_common {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before : State} {limit reserve childReserve target rawTarget : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 2+childReserve ≤ reserve) :
    FullImageExecutionPre image semantic (fullImageGetTokenRawCalled before target rawTarget) limit childReserve := by
  let out := fullImageGetTokenRawCalled before target rawTarget
  let stored := storeWord before .ss (before.regs .sp-2) (before.ip+3)
  have sp : out.regs .sp = before.regs .sp-2 := fullImageGetTokenRawCalled_sp
  have cx : out.regs .cx = before.regs .cx := rfl
  have bp : out.regs .bp = before.regs .bp := rfl
  have bx : out.regs .bx = before.regs .bx := rfl
  have segments : out.segments = before.segments := rfl
  have memory : out.memory = stored.memory := rfl
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have offset : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by have lower := pre.room.lower; omega)
  have layout : FullImageDataStackWordLayout before (before.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds, ss,
      by rw [offset]; have lower := pre.room.lower; omega,
      by rw [offset]; have upper := pre.room.upper; omega⟩
  have storedRep : RuntimeSpareRep semantic stored limit :=
    RuntimeSpareRep.fullImage_stack_store pre.representation layout
      (by rw [offset]; have floor := pre.room.spare; omega)
      (by intro symbol p q found; rw [offset]; have floor := pre.room.atomic symbol p q found; omega)
  have sameSegments : out.segments = stored.segments := segments
  have heap : MachineHeap out semantic.eval.data.heap semantic.eval.data.next := by
    have old := storedRep.runtime.evaluation.heap
    refine ⟨(congrFun segments .ds).trans old.ds, old.capacity,
      cx.trans old.frontier, old.domain, old.children, ?_⟩
    intro a p q found
    simpa only [MachineCell, loadWord, memory, sameSegments] using old.encoded a p q found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields out semantic.eval.data.next := by
    intro symbol p q found
    simpa only [MachineCell, loadWord, memory, sameSegments] using storedRep.runtime.evaluation.atomic symbol p q found
  have evaluation : EvalMemoryRep semantic.eval out := ⟨heap, atomic, bp.trans pre.representation.runtime.evaluation.cache⟩
  have representation := runtime_spare_readonly_rep storedRep evaluation memory sameSegments
  have room : RuntimeStackRoom semantic out limit childReserve := runtime_stack_room_child pre.room covered sp rfl
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := before.ip+3)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := before.ip+3)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := before.ip+3)
  have native : CodeBytesLoaded image out := by intro i byte member; rw [memory]; exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image out := by intro i byte member; rw [memory]; exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image out := by
    obtain ⟨bytes, members, loaded⟩ := patchedStored
    exact ⟨bytes, members, by intro i inside; rw [memory]; exact loaded i inside⟩
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched segments bx (by rfl)

/-- Initial queue state derives the full echo-callee resources, including the
updated source cache and reserve minus the actual near-CALL word. -/
theorem fullCompile_getToken_keyboard_queue_caller_common {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
    let called := fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached returned) target 149
    FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) called limit (reserve-2) := by
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  have cached := fullImage_getToken_keyboard_cached_common keyboard.2.2.1
  have called := fullImage_getToken_raw_call_common compiled cached (childReserve := reserve-2) (target := target) (rawTarget := 149) (by omega)
  rw [keyboard.2.2.2.2.2.1] at called
  exact called
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_keyboard_cached_common
#print axioms SlispCompiler.Correctness.fullImage_getToken_raw_call_common
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_caller_common
