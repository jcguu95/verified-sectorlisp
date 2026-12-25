import SlispCompiler.Correctness.FullImageTokenStoreResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- True private keyboard environment through token scratch STOSB.
Aided by Muse Spark and Codex. -/
private theorem queue_word {before : State} (es : before.segments .es = 0x7c0)
    (scratch : 32768 ≤ (before.regs .di).toNat) (offset : Word) :
    read16 (getTokenStore before).memory (physical fullImageKeyboardQueueSegment offset) =
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
  have point := fullImage_keyboard_private_address offset
  have bound := offset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment offset).toNat+1 < 1048576 by rw [point];omega)
  unfold read16
  rw [fullImage_token_store_byte_frame es scratch _ (Or.inr (by rw [point];omega)),
    fullImage_token_store_byte_frame es scratch _ (Or.inr (by rw [next,point];omega))]

/-- The actual high store preserves the cursor, remaining input words, handler
code and both BIOS interfaces in the same RAM, without rebuilding them. -/
theorem FullImageKeyboardEnvironment.token_store {before : State} {world : BiosWorld} {cursor : Word}
    (environment : FullImageKeyboardEnvironment before world cursor)
    (es : before.segments .es = 0x7c0) (scratch : 32768 ≤ (before.regs .di).toNat) :
    FullImageKeyboardEnvironment (getTokenStore before) world cursor := by
  have low : ∀ point : Address, point.toNat < 64512 → (getTokenStore before).memory point = before.memory point :=
    fun point bound => fullImage_token_store_byte_frame es scratch point (Or.inl bound)
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,environment.queue.2.1,environment.queue.2.2.1,?_⟩
    · change read16 (getTokenStore before).memory (physical fullImageKeyboardQueueSegment 256) = cursor
      exact (queue_word es scratch 256).trans environment.queue.1
    · intro index key found
      rw [queue_word es scratch]
      exact environment.queue.2.2.2 index key found
  · intro index bound
    rw [fullImage_token_store_byte_frame es scratch _ (Or.inr (by rw [fullImage_keyboard_private_address];omega))]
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
    · rw [fullImage_token_store_byte_frame es scratch _ (Or.inr (by decide))];exact environment.stub.stub

/-- Real emitted STOSB has a single endpoint with full resources, genuine
queue/environment, actual appended token and preserved heap/atomic fields. -/
theorem fullCompile_getToken_store_full {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (environment : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+24))
    (tokenRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65536) (nonzero : readByteReg before .al ≠ 0)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat) :
    ArchitectureCore.Step before (getTokenStore before) ∧
    FullImageExecutionPre image semantic (getTokenStore before) limit reserve ∧
    FullImageKeyboardEnvironment (getTokenStore before) world cursor ∧
    TokenPrefixRep (getTokenStore before) scratch (token++[readByteReg before .al]) ∧
    (getTokenStore before).ip = BitVec.ofNat 16 (target+25) ∧
    (getTokenStore before).regs .di = before.regs .di+1 := by
  obtain ⟨step,tokenPost,_,ip,di⟩ := fullCompile_getToken_native_store_prefix compiled pre found entry tokenRep destination room nonzero heapScratch
  have es : before.segments .es = 0x7c0 := by rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  exact ⟨step,pre.token_store compiled heapScratch,environment.token_store es (by omega),tokenPost,ip,di⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.token_store
#print axioms SlispCompiler.Correctness.fullCompile_getToken_store_full
