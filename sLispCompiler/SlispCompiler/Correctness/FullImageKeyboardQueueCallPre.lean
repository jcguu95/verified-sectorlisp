import SlispCompiler.Correctness.FullImageKeyboardQueueRuntimeFrame
import SlispCompiler.Correctness.FullImageExecutionPre

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000

/- Preserve the actual compiled native and patched runtime at the same
keyboard return, with the original common contract. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_compiled_code {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    {flagsImage : Word} (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before) (layout : InterruptLayout before) :
    CodeBytesLoaded image (fullImageKeyboardQueueReturned before flagsImage) ∧
    RuntimePatchesLoaded image (fullImageKeyboardQueueReturned before flagsImage) ∧
    PatchedRuntimeCodeLoaded image (fullImageKeyboardQueueReturned before flagsImage) := by
  have execution := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  have frame (offset : Word) :
      (fullImageKeyboardQueueReturned before flagsImage).memory (physical 0x2000 offset) =
        before.memory (physical 0x2000 offset) := by
    have bounded := offset.isLt
    have point : (physical 0x2000 offset).toNat = 131072 + offset.toNat := by
      change (131072 + offset.toNat) % 1048576 = 131072 + offset.toNat
      exact Nat.mod_eq_of_lt (by omega)
    exact fullImage_keyboard_queue_call_byte_frame loaded vector layout
      (by rw [point]; omega) (Or.inr (by rw [point]; have upper := pre.room.upper; omega))
  have native : CodeBytesLoaded image (fullImageKeyboardQueueReturned before flagsImage) := by
    intro index byte selected
    have original := pre.nativeCode index byte selected
    rw [execution] at original ⊢
    exact (frame (BitVec.ofNat 16 (image.layout.codeStart + index))).trans original
  have patched : RuntimePatchesLoaded image (fullImageKeyboardQueueReturned before flagsImage) := by
    intro offset byte selected
    have original := pre.runtimeWrites offset byte selected
    rw [execution] at original ⊢
    exact (frame (BitVec.ofNat 16 offset)).trans original
  obtain ⟨byte, members, _⟩ := pre.patchedRuntime
  exact ⟨native, patched, byte, members, fun offset bound => patched offset (byte offset) (members offset bound)⟩

/-- Initial keyboard code/vector/input and original call resources construct
an actual serviced execution and the SAME full-image common call contract.
This theorem does not assume the source reader result or a successful child run. -/
theorem fullImage_keyboard_queue_common_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld}
    {limit reserve : Nat} {environment : Ptr} {cursor : Word}
    {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (covered : 12 ≤ reserve)
    (decoded : ArchitectureCore.decode (fetch before) = some (.interrupt 0x16, 2))
    (valid : FlagsImage before.flags flagsImage) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor)
    (available : world.keys = key :: remaining) (function : readByteReg before .ah = 0) :
    SectorLisp.X86.BiosExecution 12 before (fullImageKeyboardQueueReturned before flagsImage) world
      {world with keys := remaining} [.keyboard key] ∧
    FullImageCallPre image semantic (fullImageKeyboardQueueReturned before flagsImage) limit reserve environment ∧
    FullImageKeyboardQueueRep (fullImageKeyboardQueueReturned before flagsImage)
      {world with keys := remaining} (cursor + 2) := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have layout : InterruptLayout before := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  have resources := fullImage_keyboard_queue_resource_return decoded valid loaded vector keys
    pre.representation pre.room covered ss available function pre.bx
  have frame := fullImage_keyboard_queue_state_frame decoded valid loaded vector keys layout available function pre.bx
  obtain ⟨native, patches, patched⟩ := fullImage_keyboard_queue_compiled_code compiled pre.toExecutionPre loaded vector layout
  have common : FullImageCallPre image semantic (fullImageKeyboardQueueReturned before flagsImage)
      limit reserve environment := by
    refine ⟨resources.2.1, resources.2.2.1, native, patches, patched,
      (congrFun frame.segments .cs).trans pre.codeSegment,
      (congrFun frame.segments .ds).trans pre.dataSegment,
      (congrFun frame.segments .ss).trans pre.stackSegment,
      (congrFun frame.segments .es).trans pre.extraSegment,
      (frame.registers .bx (by decide)).trans pre.bx, ?_,
      (frame.registers .dx (by decide)).trans pre.environmentWord, pre.environmentBound⟩
    rw [frame.flags]; exact pre.direction
  exact ⟨resources.1, common, resources.2.2.2⟩


/-- READ and native GetToken may give DX an input-cache role. This entry keeps
all original execution resources without imposing an environment-word role. -/
theorem fullImage_keyboard_queue_execution_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld}
    {limit reserve : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : 12 ≤ reserve)
    (decoded : ArchitectureCore.decode (fetch before) = some (.interrupt 0x16, 2))
    (valid : FlagsImage before.flags flagsImage) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor)
    (available : world.keys = key :: remaining) (function : readByteReg before .ah = 0) :
    SectorLisp.X86.BiosExecution 12 before (fullImageKeyboardQueueReturned before flagsImage) world
      {world with keys := remaining} [.keyboard key] ∧
    FullImageExecutionPre image semantic (fullImageKeyboardQueueReturned before flagsImage) limit reserve ∧
    FullImageKeyboardQueueRep (fullImageKeyboardQueueReturned before flagsImage)
      {world with keys := remaining} (cursor + 2) := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have layout : InterruptLayout before := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  have resources := fullImage_keyboard_queue_resource_return decoded valid loaded vector keys
    pre.representation pre.room covered ss available function pre.bx
  have frame := fullImage_keyboard_queue_state_frame decoded valid loaded vector keys layout available function pre.bx
  obtain ⟨native, patches, patched⟩ := fullImage_keyboard_queue_compiled_code compiled pre loaded vector layout
  have common : FullImageExecutionPre image semantic (fullImageKeyboardQueueReturned before flagsImage)
      limit reserve := by
    refine ⟨resources.2.1, resources.2.2.1, native, patches, patched,
      (congrFun frame.segments .cs).trans pre.codeSegment,
      (congrFun frame.segments .ds).trans pre.dataSegment,
      (congrFun frame.segments .ss).trans pre.stackSegment,
      (congrFun frame.segments .es).trans pre.extraSegment,
      (frame.registers .bx (by decide)).trans pre.bx, ?_⟩
    rw [frame.flags]; exact pre.direction
  exact ⟨resources.1, common, resources.2.2.2⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_compiled_code
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_common_return

#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_execution_return
