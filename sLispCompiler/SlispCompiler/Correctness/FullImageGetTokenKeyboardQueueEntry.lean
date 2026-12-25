import SlispCompiler.Correctness.FullImageKeyboardQueueCallPre
import SlispCompiler.Correctness.FullImageKeyboardQueueGlobalFrame
import SlispCompiler.Correctness.FullImageGetTokenBodyEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
/- Derive the native compiler label21 entry and real queue service from its
bytes and initial RAM, not a supplied successful firmware history.
Aided by Muse Spark and Codex. -/

/-- XOR AX,AX changes arithmetic flags but preserves all original execution
resources, including the full spare interval and current stack reserve. -/
theorem fullImage_getToken_keyboard_clear_pre {image : Image} {semantic : RuntimeEvalState}
    {before : State} {limit reserve : Nat} (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (fullImageGetTokenKeyboardCleared before) limit reserve := by
  let out := fullImageGetTokenKeyboardCleared before
  have memory : out.memory = before.memory := rfl
  have segments : out.segments = before.segments := rfl
  have cx : out.regs .cx = before.regs .cx := rfl
  have bp : out.regs .bp = before.regs .bp := rfl
  have sp : out.regs .sp = before.regs .sp := rfl
  have old := pre.representation.runtime.evaluation
  have heap : MachineHeap out semantic.eval.data.heap semantic.eval.data.next := by
    refine ⟨(congrFun segments .ds).trans old.heap.ds, old.heap.capacity,
      cx.trans old.heap.frontier, old.heap.domain, old.heap.children, ?_⟩
    intro a p q found
    simpa only [MachineCell, loadWord, memory, segments] using old.heap.encoded a p q found
  have atomic : AtomicFieldsRep semantic.eval.atomicFields out semantic.eval.data.next := by
    intro symbol p q found
    simpa only [MachineCell, loadWord, memory, segments] using old.atomic symbol p q found
  have rep := runtime_spare_readonly_rep pre.representation ⟨heap, atomic, bp.trans old.cache⟩ memory segments
  have room : RuntimeStackRoom semantic out limit reserve := by
    constructor
    · rw [sp]; exact pre.room.lower
    · rw [sp]; exact pre.room.upper
    · rw [sp]; exact pre.room.spare
    · intro symbol p q found
      rw [sp]; exact pre.room.atomic symbol p q found
  exact ⟨rep, room, pre.nativeCode, pre.runtimeWrites, pre.patchedRuntime,
    pre.codeSegment, pre.dataSegment, pre.stackSegment, pre.extraSegment, pre.bx, pre.direction⟩

theorem fullImage_getToken_keyboard_clear_function (before : State) :
    readByteReg (fullImageGetTokenKeyboardCleared before) .ah = 0 := by
  simp [fullImageGetTokenKeyboardCleared, nativeGetTokenClearInstruction, RuntimeCore.execute,
    LogicCore.execute, wordXorData, setFlags, setIp, setReg, readByteReg,
    byteRegWord, byteRegHigh]

private theorem keyboard_loaded_from_code {image : Image} {before : State} {target : Nat}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target - image.layout.codeStart)).take 6 =
      [0x31, 0xc0, 0xcd, 0x16, 0x89, 0xc5].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before) : NativeGetTokenKeyboardLoaded image before target := by
  intro index byte selected
  have bound : index < 6 := by
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    simpa using inside
  have same := congrArg (fun bytes : List Byte => bytes[index]?) window
  simp only [List.getElem?_take, bound, ite_eq_left, List.getElem?_drop, selected] at same
  have memory := code (target - image.layout.codeStart + index) byte same
  have address : image.layout.codeStart + (target - image.layout.codeStart + index) = target + index := by omega
  simpa [address] using memory

/-- The INT is decoded from the real compiler label21 bytes after the actual
XOR state transition. There is no successful interrupt execution premise. -/
theorem fullCompile_getToken_keyboard_queue_decode {text : String} {image : Image}
    {before : State} {target : Nat} (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target) :
    ArchitectureCore.decode (fetch (fullImageGetTokenKeyboardCleared before)) = some (.interrupt 0x16, 2) := by
  obtain ⟨actual, actualFound, base, window⟩ := fullCompile_nativeGetTokenKeyboardCode compiled
  have same : actual = target := by
    rw [found] at actualFound
    injection actualFound with eq
    exact eq.symm
  subst actual
  have loaded := keyboard_loaded_from_code base window code
  have clearedCs : (fullImageGetTokenKeyboardCleared before).segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have clearedIp : (fullImageGetTokenKeyboardCleared before).ip = BitVec.ofNat 16 (target + 2) := by
    simp [fullImageGetTokenKeyboardCleared, nativeGetTokenClearInstruction, RuntimeCore.execute,
      LogicCore.execute, setIp, entry, BitVec.ofNat_add_ofNat]
  have b2 := loaded 2 (BitVec.ofNat 8 0xcd) (by rfl)
  have b3 := loaded 3 (BitVec.ofNat 8 0x16) (by rfl)
  have fetched : (fetch (fullImageGetTokenKeyboardCleared before)).take 2 = [0xcd, 0x16] := by
    unfold fetch
    rw [← List.map_take]
    have range : (List.range 6).take 2 = [0, 1] := by decide
    rw [range]
    simp only [List.map_cons, List.map_nil]
    rw [clearedCs, clearedIp]
    have a0 : BitVec.ofNat 16 (target + 2) + BitVec.ofNat 16 0 = BitVec.ofNat 16 (target + 2) := by simp
    have a1 : BitVec.ofNat 16 (target + 2) + BitVec.ofNat 16 1 = BitVec.ofNat 16 (target + 3) := by
      simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target + 2) 1
    rw [a0, a1]
    change [(before.memory _).toNat, (before.memory _).toNat] = _
    simp only [b2, b3, BitVec.toNat_ofNat]
  have decoded : ArchitectureCore.decode ([0xcd, 0x16] ++ (fetch (fullImageGetTokenKeyboardCleared before)).drop 2) =
      some (.interrupt 0x16, 2) := by rfl
  rwa [← fetched, List.take_append_drop] at decoded

/-- The compiler XOR plus actual INT/body/IRET constructs thirteen CPU steps,
ordered observations and the same original full-image execution resources. -/
theorem fullCompile_getToken_keyboard_queue_entry {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    let out := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
    ArchitectureCore.Steps 13 before out ∧
    SectorLisp.X86.BiosExecution 13 before out world {world with keys := remaining} [.keyboard key] ∧
    FullImageExecutionPre image semantic out limit reserve ∧
    FullImageKeyboardQueueRep out {world with keys := remaining} (cursor + 2) ∧
    FullImageTeletypeStubLoaded out ∧ out.regs .ax = key.word ∧
    out.ip = BitVec.ofNat 16 (target + 4) ∧
    observeBiosEvents world [.keyboard key] = some {world with keys := remaining} := by
  let cleared := fullImageGetTokenKeyboardCleared before
  have clearPre := fullImage_getToken_keyboard_clear_pre pre
  have decoded := fullCompile_getToken_keyboard_queue_decode compiled pre.nativeCode pre.codeSegment found entry
  have function := fullImage_getToken_keyboard_clear_function before
  have loadedClear : FullImageKeyboardQueueCodeLoaded cleared := loaded
  have vectorClear : FullImageKeyboardQueueVectorLoaded cleared := vector
  have keysClear : FullImageKeyboardQueueRep cleared world cursor := keys
  have teletypeClear : FullImageTeletypeStubLoaded cleared := teletype.memory_frame (by rfl)
  have ss : cleared.segments .ss = 0x7c0 := by
    rw [clearPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout cleared := by
    have lower : 512 + reserve ≤ (cleared.regs .sp).toNat := clearPre.room.lower
    exact ⟨ss, by omega, clearPre.room.upper⟩
  have actual := fullImage_keyboard_queue_bios_execution decoded valid loadedClear vectorClear keysClear ss available function
  obtain ⟨actualTarget, actualFound, implementation⟩ :=
    fullCompile_getToken_label21_keyboard_event compiled pre.nativeCode pre.codeSegment actual.1
  have same : actualTarget = target := by
    rw [found] at actualFound
    injection actualFound with eq
    exact eq.symm
  subst actualTarget
  have execution := implementation entry
  have common := fullImage_keyboard_queue_execution_return compiled clearPre covered decoded valid
    loadedClear vectorClear keysClear available function
  have control := fullImage_keyboard_queue_control_return decoded valid loadedClear vectorClear keysClear layout available function
  have stub := fullImage_keyboard_queue_teletype_frame (image := flagsImage) loadedClear vectorClear layout teletypeClear
  refine ⟨execution.1, execution.2.1, common.2.1, common.2.2, stub, control.2.2.2.2.2.1, ?_, execution.2.2⟩
  rw [control.2.1]
  simp [fullImageGetTokenKeyboardCleared, nativeGetTokenClearInstruction, RuntimeCore.execute,
    LogicCore.execute, setIp, entry, BitVec.ofNat_add_ofNat, Nat.add_assoc]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_getToken_keyboard_clear_pre
#print axioms SlispCompiler.Correctness.fullImage_getToken_keyboard_clear_function
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_decode
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_entry
