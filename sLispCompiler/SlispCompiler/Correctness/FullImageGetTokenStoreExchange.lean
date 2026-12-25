import SlispCompiler.Correctness.FullImageTokenStoreEnvironment
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual STOSB/XCHG reaches relocated keyboard label21.
Aided by Muse Spark and Codex. -/
def nativeGetTokenExchange (before : State) := RuntimeCore.execute false (getTokenSiteInstruction .exchange) 1 before
/-- Real emitted XCHG AX,SI at label20+25. -/
theorem fullCompile_getToken_native_exchange_step {text : String} {image : Image}
    {before : State} {target : Nat} (compiled : Full.compile text = .ok image)
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+25)) :
    ArchitectureCore.Step before (nativeGetTokenExchange before) := by
  obtain ⟨actual,error,actualFound,_,base,_,window,_⟩ := fullCompile_getToken_buffer_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have selected := congrArg (fun bytes : List Byte => bytes[1]?) window
  simp only [List.getElem?_take,show 1 < 2 by decide,ite_eq_left,List.getElem?_drop] at selected
  have byte := code (target-image.layout.codeStart+24+1) (BitVec.ofNat 8 0x96) selected
  have address : image.layout.codeStart+(target-image.layout.codeStart+24+1) = target+25 := by omega
  rw [address] at byte
  have fetched : (fetch before).take 1 = [0x96] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 1 = [0] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 (target+25) : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+25) from BitVec.ofNat_add_ofNat (target+25) 0,byte]
    rfl
  have decoded : ArchitectureCore.decode (0x96::(fetch before).drop 1) =
      some (.base (getTokenSiteInstruction .exchange),1) := by rfl
  rw [show (0x96::(fetch before).drop 1) = [0x96]++(fetch before).drop 1 by rfl,
    ← fetched,List.take_append_drop] at decoded
  exact ⟨.base (getTokenSiteInstruction .exchange),1,decoded,.base false _ 1 before⟩


/-- XCHG changes only AX/SI metadata and preserves current full resources. -/
theorem FullImageExecutionPre.token_exchange {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) :
    FullImageExecutionPre image semantic (nativeGetTokenExchange before) limit reserve := by
  exact pre.scratch_readonly compiled (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)

/-- Actual store and exchange reach the real label21 with full resources,
queue/environment and appended token prefix at the SAME two-step endpoint. -/
theorem fullCompile_getToken_store_exchange {text : String} {image : Image}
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
    let out := nativeGetTokenExchange (getTokenStore before)
    ArchitectureCore.Steps 2 before out ∧
    FullImageExecutionPre image semantic out limit reserve ∧
    FullImageKeyboardEnvironment out world cursor ∧
    TokenPrefixRep out scratch (token++[readByteReg before .al]) ∧
    lookupLabel image.labels 21 = .ok (target+26) ∧ out.ip = BitVec.ofNat 16 (target+26) ∧
    out.regs .di = before.regs .di+1 ∧ out.regs .ax = before.regs .si ∧ out.regs .si = before.regs .ax := by
  obtain ⟨store,storePre,storeEnvironment,stored,ip,di⟩ := fullCompile_getToken_store_full compiled pre environment found entry tokenRep destination room nonzero heapScratch
  have exchange := fullCompile_getToken_native_exchange_step compiled storePre.nativeCode storePre.codeSegment found ip
  let out := nativeGetTokenExchange (getTokenStore before)
  have ready := storePre.token_exchange compiled
  have keyboard := storeEnvironment.memory_frame (out := out) (by rfl)
  have copied : TokenPrefixRep out scratch (token++[readByteReg before .al]) := by
    refine ⟨stored.bound,stored.nonzero,?_⟩
    intro i bound
    exact stored.bytes i bound
  obtain ⟨actual,error,actualFound,_,_,_,_,label21⟩ := fullCompile_getToken_buffer_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have finalIp : out.ip = BitVec.ofNat 16 (target+26) := by
    change (getTokenStore before).ip+1 = _
    rw [ip]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+25) 1
  have finalDi : out.regs .di = before.regs .di+1 := di
  exact ⟨.succ store (.succ exchange (.zero _)),ready,keyboard,copied,label21,finalIp,finalDi,rfl,rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_native_exchange_step
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.token_exchange
#print axioms SlispCompiler.Correctness.fullCompile_getToken_store_exchange
