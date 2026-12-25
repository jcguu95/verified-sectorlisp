import SlispCompiler.Correctness.FullImageGetTokenBufferGuard
import SectorLisp.X86.GetTokenStoreFrames
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual native STOSB and real token/heap representation.
Aided by Muse Spark and Codex. -/
/-- Decode and execute the real full compiler STOSB at label20+24. -/
theorem fullCompile_getToken_native_store_step {text : String} {image : Image}
    {before : State} {target : Nat} (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+24)) :
    ArchitectureCore.Step before (getTokenStore before) := by
  obtain ⟨actual,error,actualFound,_,base,_,window,_⟩ := fullCompile_getToken_buffer_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have selected := congrArg (fun bytes : List Byte => bytes[0]?) window
  simp only [List.getElem?_take,show 0 < 2 by decide,ite_eq_left,List.getElem?_drop] at selected
  have byte := code (target-image.layout.codeStart+24) (BitVec.ofNat 8 0xaa) selected
  have address : image.layout.codeStart+(target-image.layout.codeStart+24) = target+24 := by omega
  rw [address] at byte
  have fetched : (fetch before).take 1 = [0xaa] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 1 = [0] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 (target+24) : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+24) from BitVec.ofNat_add_ofNat (target+24) 0,byte]
    rfl
  have decoded : ArchitectureCore.decode (0xaa::(fetch before).drop 1) =
      some (.base (getTokenSiteInstruction .store),1) := by rfl
  rw [show (0xaa::(fetch before).drop 1) = [0xaa]++(fetch before).drop 1 by rfl,
    ← fetched,List.take_append_drop] at decoded
  exact ⟨.base (getTokenSiteInstruction .store),1,decoded,.base false _ 1 before⟩

/-- The actual emitted STOSB appends current AL and preserves all allocated
heap cells and atomic fields. Full spare/code/keyboard/caller frames are
separate duties; this does not assume their successful continuation. -/
theorem fullCompile_getToken_native_store_prefix {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+24))
    (tokenRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65536)
    (nonzero : readByteReg before .al ≠ 0)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat) :
    ArchitectureCore.Step before (getTokenStore before) ∧
    TokenPrefixRep (getTokenStore before) scratch (token++[readByteReg before .al]) ∧
    EvalMemoryRep semantic.eval (getTokenStore before) ∧
    (getTokenStore before).ip = BitVec.ofNat 16 (target+25) ∧
    (getTokenStore before).regs .di = before.regs .di+1 := by
  have es : before.segments .es = 0x7c0 := by
    rw [pre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds := pre.representation.runtime.evaluation.heap.ds
  have represented := get_token_store_eval_memory pre.representation.runtime.evaluation es heapScratch
  have copied := get_token_store_prefix tokenRep destination ds es room nonzero
  have ip : (getTokenStore before).ip = BitVec.ofNat 16 (target+25) := by
    change before.ip+1 = _
    rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+24) 1
  have di : (getTokenStore before).regs .di = before.regs .di+1 := by
    change before.regs .di+stringDelta before 1 = _
    simp [stringDelta,pre.direction]
  exact ⟨fullCompile_getToken_native_store_step compiled pre.nativeCode pre.codeSegment found entry,copied,represented,ip,di⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_store_step
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_store_prefix
