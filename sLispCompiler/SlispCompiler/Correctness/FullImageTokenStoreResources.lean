import SlispCompiler.Correctness.FullImageGetTokenNativeStore
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Complete live resources through actual high token scratch.
Aided by Muse Spark and Codex. -/
/-- High token scratch leaves every low or higher physical byte intact. -/
theorem fullImage_token_store_byte_frame {before : State}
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

private theorem low_offset {before : State}
    (ds : before.segments .ds = 0x7c0) (es : before.segments .es = 0x7c0)
    (scratch : 32768 ≤ (before.regs .di).toNat) (offset : Nat) (bound : offset < 32768) :
    (getTokenStore before).memory (physical (before.segments .ds) (BitVec.ofNat 16 offset)) =
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset)) := by
  apply fullImage_token_store_byte_frame es scratch
  left
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show offset < 65536 by omega)]
  omega

/-- Token scratch preserves spare bytes, symbol scan, stack room and every
compiled code byte together with heap/cache; no new resource charge occurs. -/
theorem FullImageExecutionPre.token_store {text : String} {image : Image}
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
    exact low_offset ds es lower offset (by have ordered := pre.representation.spare.ordered;have bounded := pre.representation.spare.bounded;omega)
  have spare : ReaderSpareBytes (getTokenStore before) semantic.finish limit := by
    apply reader_spare_byte_frame pre.representation.spare (by rfl)
    intro offset above below
    exact low_offset ds es lower offset (by have bounded := pre.representation.spare.bounded;omega)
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
    apply fullImage_token_store_byte_frame es lower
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
theorem fullImage_token_store_caller_word {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat} {offset : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (scratch : 32768 ≤ (before.regs .di).toNat) (bound : offset.toNat+1 < 32768) :
    loadWord (getTokenStore before) .ss offset = loadWord before .ss offset := by
  have es : before.segments .es = 0x7c0 := by rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ss : before.segments .ss = 0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  exact get_token_store_stack_word es ss scratch bound
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_token_store_byte_frame
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.token_store
#print axioms SlispCompiler.Correctness.fullImage_token_store_caller_word
