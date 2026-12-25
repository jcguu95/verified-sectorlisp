import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueResources
import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
import SectorLisp.X86.InternSaveFrames
import SectorLisp.X86.InternPreparationRep
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Current Intern stack/cache resources, aided by Muse Spark and Codex. -/
theorem fullImage_intern_save_common {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before : State} {limit reserve childReserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 2+childReserve ≤ reserve) :
    FullImageExecutionPre image semantic (internSave before) limit childReserve := by
  let out := internSave before
  let stored := storeWord before .ss (before.regs .sp-2) (before.regs .cx)
  have sp : out.regs .sp = before.regs .sp-2 := rfl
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
  have nativeStored := pre.nativeCode.fullImage_stack_store compiled ss layout.upper (value := before.regs .cx)
  have runtimeStored := pre.runtimeWrites.fullImage_stack_store compiled ss layout.upper (value := before.regs .cx)
  have patchedStored := pre.patchedRuntime.fullImage_stack_store compiled ss layout.upper (value := before.regs .cx)
  have native : CodeBytesLoaded image out := by intro i byte member; rw [memory]; exact nativeStored i byte member
  have runtime : RuntimePatchesLoaded image out := by intro i byte member; rw [memory]; exact runtimeStored i byte member
  have patched : PatchedRuntimeCodeLoaded image out := by
    obtain ⟨bytes, members, loaded⟩ := patchedStored
    exact ⟨bytes, members, by intro i inside; rw [memory]; exact loaded i inside⟩
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched segments bx (by rfl)

theorem FullImageKeyboardEnvironment.intern_save {before : State} {world : BiosWorld} {cursor : Word}
    (environment : FullImageKeyboardEnvironment before world cursor)
    (ss : before.segments .ss = 0x7c0) (lower : 2 ≤ (before.regs .sp).toNat) :
    FullImageKeyboardEnvironment (internSave before) world cursor := by
  let stored := storeWord before .ss (before.regs .sp-2) (before.regs .cx)
  have offset : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 := word_decrement_toNat _ 2 lower
  have address : (physical (before.segments .ss) (before.regs .sp-2)).toNat =
      31744+(before.regs .sp).toNat-2 := by
    rw [ss, physical_boot_toNat, offset]
    omega
  have frame : FullImageScratchFrame before stored 2 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro point outside
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .cx) point = _
    exact write16_interval_frame (lower := 31744+(before.regs .sp).toNat-2)
      (upper := 31744+(before.regs .sp).toNat)
      (by rw [address]; omega) (by rw [address]; omega) (by rw [address]; omega) outside
  exact (environment.scratch_frame frame lower rfl).memory_frame (by rfl)

theorem fullImage_intern_prepared_common {image : Image} {semantic : RuntimeEvalState}
    {before : State} {limit reserve : Nat} (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic (before.regs .di-before.regs .cx+1))
      (internPreparation4 false before) limit reserve := by
  let out := internPreparation4 false before
  let semanticOut := fullImageKeyboardCachedSemantic semantic (before.regs .di-before.regs .cx+1)
  have memory : out.memory = before.memory := rfl
  have segments : out.segments = before.segments := rfl
  have cx : out.regs .cx = before.regs .cx := rfl
  have sp : out.regs .sp = before.regs .sp := rfl
  have cache : out.regs .bp = semanticOut.eval.cache := by
    change (internPreparation4 false before).regs .bp=before.regs .di-before.regs .cx+1
    intern_preparation_simp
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

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_save_common
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.intern_save
#print axioms SlispCompiler.Correctness.fullImage_intern_prepared_common
