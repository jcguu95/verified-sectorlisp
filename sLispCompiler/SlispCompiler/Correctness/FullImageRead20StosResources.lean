import SlispCompiler.Correctness.FullImageRead20StoreProvenance
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SectorLisp.X86.GetTokenStoreFrames
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Complete live resources through actual high token scratch.
Aided by Muse Spark and Codex. -/
/-- High token scratch leaves every low or higher physical byte intact. -/
theorem fullImage_read20_stos_byte_frame {before : State}
    (es : before.segments .es = 0x7c0) (scratch : 32768 ≤ (before.regs .di).toNat)
    (point : Address) (outside : point.toNat < 64512 ∨ 97280 ≤ point.toNat) :
    (getTokenStore before).memory point = before.memory point := by
  apply get_token_store_byte_frame
  intro same
  have target : (physical (before.segments .es) (before.regs .di)).toNat = 31744+(before.regs .di).toNat := by rw [es,physical_boot_toNat]
  have equal := congrArg BitVec.toNat same
  rw [target] at equal
  have bound := (before.regs .di).isLt
  omega

private theorem read20_stos_low_offset {before : State}
    (ds : before.segments .ds = 0x7c0) (es : before.segments .es = 0x7c0)
    (scratch : 32768 ≤ (before.regs .di).toNat) (offset : Nat) (bound : offset < 32768) :
    (getTokenStore before).memory (physical (before.segments .ds) (BitVec.ofNat 16 offset)) =
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset)) := by
  apply fullImage_read20_stos_byte_frame es scratch
  left
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show offset < 65536 by omega)]
  omega

/-- Token scratch preserves spare bytes, symbol scan, stack room and every
compiled code byte together with heap/cache; no new resource charge occurs. -/
theorem FullImageExecutionPre.read20_stos {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (scratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat) :
    FullImageExecutionPre image semantic (getTokenStore before) limit reserve := by
  have ds := pre.representation.runtime.evaluation.heap.ds
  have es : before.segments .es = 0x7c0 := by
    rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 32768 ≤ (before.regs .di).toNat := by omega
  have evaluation := get_token_store_eval_memory pre.representation.runtime.evaluation es scratch
  have scan : SymbolScanRep (getTokenStore before) 0 semantic.records semantic.finish := by
    apply symbol_scan_frame pre.representation.runtime.symbols
    intro offset bound
    change (getTokenStore before).memory (physical (before.segments .ds) (BitVec.ofNat 16 offset)) = _
    exact read20_stos_low_offset ds es lower offset (by have ordered := pre.representation.spare.ordered;have bounded := pre.representation.spare.bounded;omega)
  have spare : ReaderSpareBytes (getTokenStore before) semantic.finish limit := by
    apply reader_spare_byte_frame pre.representation.spare (by rfl)
    intro offset above below
    exact read20_stos_low_offset ds es lower offset (by have bounded := pre.representation.spare.bounded;omega)
  have representation : RuntimeSpareRep semantic (getTokenStore before) limit := ⟨⟨evaluation,scan⟩,spare⟩
  have stack : (getTokenStore before).regs .sp = before.regs .sp := rfl
  have room : RuntimeStackRoom semantic (getTokenStore before) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [stack];exact pre.room.lower
    · rw [stack];exact pre.room.upper
    · rw [stack];exact pre.room.spare
    · intro symbol car cdr defined
      rw [stack];exact pre.room.atomic symbol car cdr defined
  have execution := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  have codeByte (offset : Word) : (getTokenStore before).memory (physical 0x2000 offset) = before.memory (physical 0x2000 offset) := by
    apply fullImage_read20_stos_byte_frame es lower
    right
    have bound := offset.isLt
    change 97280 ≤ (131072+offset.toNat)%1048576
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have native : CodeBytesLoaded image (getTokenStore before) := by
    intro index byte selected
    have original := pre.nativeCode index byte selected
    change (getTokenStore before).memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (image.layout.codeStart+index))) = byte
    rw [execution] at original ⊢
    exact (codeByte _).trans original
  have runtime : RuntimePatchesLoaded image (getTokenStore before) := by
    intro offset byte selected
    have original := pre.runtimeWrites offset byte selected
    change (getTokenStore before).memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset)) = byte
    rw [execution] at original ⊢
    exact (codeByte _).trans original
  obtain ⟨byte,members,_⟩ := pre.patchedRuntime
  have patched : PatchedRuntimeCodeLoaded image (getTokenStore before) :=
    ⟨byte,members,fun offset bound => runtime offset (byte offset) (members offset bound)⟩
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched (by rfl) (by rfl) (by rfl)

/-- Actual STOSB preserves every low caller stack word, not a reconstructed
caller snapshot. This applies independently of the scanner byte prefix. -/
theorem fullImage_read20_stos_caller_word {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat} {offset : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (scratch : 32768 ≤ (before.regs .di).toNat) (bound : offset.toNat+1 < 32768) :
    loadWord (getTokenStore before) .ss offset = loadWord before .ss offset := by
  have es : before.segments .es = 0x7c0 := by rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ss : before.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  exact get_token_store_stack_word es ss scratch bound
private theorem read20_stos_queue_word {before : State} (es : before.segments .es = 0x7c0)
    (scratch : 32768 ≤ (before.regs .di).toNat) (offset : Word) :
    read16 (getTokenStore before).memory (physical fullImageKeyboardQueueSegment offset) =
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
  have point := fullImage_keyboard_private_address offset
  have bound := offset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment offset).toNat+1 < 1048576 by rw [point];omega)
  unfold read16
  rw [fullImage_read20_stos_byte_frame es scratch _ (Or.inr (by rw [point];omega)),
    fullImage_read20_stos_byte_frame es scratch _ (Or.inr (by rw [next,point];omega))]

/-- The actual high store preserves the cursor, remaining input words, handler
code and both BIOS interfaces in the same RAM, without rebuilding them. -/
theorem FullImageKeyboardEnvironment.read20_stos {before : State} {world : BiosWorld} {cursor : Word}
    (environment : FullImageKeyboardEnvironment before world cursor)
    (es : before.segments .es = 0x7c0) (scratch : 32768 ≤ (before.regs .di).toNat) :
    FullImageKeyboardEnvironment (getTokenStore before) world cursor := by
  have low : ∀ point : Address, point.toNat < 64512 → (getTokenStore before).memory point = before.memory point :=
    fun point bound => fullImage_read20_stos_byte_frame es scratch point (Or.inl bound)
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,environment.queue.2.1,environment.queue.2.2.1,?_⟩
    · change read16 (getTokenStore before).memory (physical fullImageKeyboardQueueSegment 256) = cursor
      exact (read20_stos_queue_word es scratch 256).trans environment.queue.1
    · intro index key found
      rw [read20_stos_queue_word es scratch]
      exact environment.queue.2.2.2 index key found
  · intro index bound
    rw [fullImage_read20_stos_byte_frame es scratch _ (Or.inr (by rw [fullImage_keyboard_private_address];omega))]
    exact environment.code index bound
  · constructor
    · change read16 (getTokenStore before).memory 88 = 0
      unfold read16
      rw [low 88 (by decide),low (88+1) (by decide)]
      exact environment.vector.1
    · change read16 (getTokenStore before).memory 90 = fullImageKeyboardQueueSegment
      unfold read16
      rw [low 90 (by decide),low (90+1) (by decide)]
      exact environment.vector.2
  · constructor
    · rw [low 64 (by decide)];exact environment.stub.vector0
    · rw [low 65 (by decide)];exact environment.stub.vector1
    · rw [low 66 (by decide)];exact environment.stub.vector2
    · rw [low 67 (by decide)];exact environment.stub.vector3
    · rw [fullImage_read20_stos_byte_frame es scratch _ (Or.inr (by decide))];exact environment.stub.stub

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_byte_frame
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.read20_stos
#print axioms SlispCompiler.Correctness.fullImage_read20_stos_caller_word

#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.read20_stos
