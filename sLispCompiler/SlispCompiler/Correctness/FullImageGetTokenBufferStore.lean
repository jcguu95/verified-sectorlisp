import SlispCompiler.Correctness.FullImageGetTokenStoreExchange
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual complete guarded token-byte write, aided by Muse Spark and Codex. -/
private theorem steps_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih last)

/-- Actual CMP/JA/E9/STOSB/XCHG reaches label21 in five instructions, with
full original resources and real appended token at the SAME endpoint. Live
buffer/destination/room scalars suffice; no successful continuation is given. -/
theorem fullCompile_getToken_buffer_store {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (environment : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+12))
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat)
    (tokenRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65536) (nonzero : readByteReg before .al ≠ 0)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat) :
    let ready := nativeGetTokenBufferStoreReady before
    let out := nativeGetTokenExchange (getTokenStore ready)
    ArchitectureCore.Steps 5 before out ∧
    FullImageExecutionPre image semantic out limit reserve ∧
    FullImageKeyboardEnvironment out world cursor ∧
    TokenPrefixRep out scratch (token++[readByteReg before .al]) ∧
    lookupLabel image.labels 21 = .ok (target+26) ∧ out.ip = BitVec.ofNat 16 (target+26) ∧
    out.regs .di = before.regs .di+1 ∧ out.regs .ax = before.regs .si ∧ out.regs .si = before.regs .ax ∧
    (∀ offset : Word, offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset) := by
  obtain ⟨guard,guardPre,guardEnvironment,ip,memory,segments,regs⟩ :=
    fullCompile_getToken_buffer_guard compiled pre environment found entry safe
  let ready := nativeGetTokenBufferStoreReady before
  have copied : TokenPrefixRep ready scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i bound
    rw [memory,segments]
    exact tokenRep.bytes i bound
  have di : ready.regs .di = before.regs .di := congrFun regs .di
  have character : readByteReg ready .al = readByteReg before .al := by
    unfold readByteReg
    rw [show ready.regs = before.regs from regs]
  have currentDestination : ready.regs .di = BitVec.ofNat 16 (scratch+token.length) := di.trans destination
  obtain ⟨store,storePre,storeEnvironment,stored,label21,finalIp,finalDi,ax,si⟩ :=
    fullCompile_getToken_store_exchange (before := ready) compiled guardPre guardEnvironment found ip copied currentDestination room
      (by rw [character];exact nonzero) (by rw [di];exact heapScratch)
  refine ⟨steps_append guard store,storePre,storeEnvironment,?_,label21,finalIp,?_,?_,?_,?_⟩
  · simpa only [character] using stored
  · simpa only [di] using finalDi
  · exact ax.trans (congrFun regs .si)
  · exact si.trans (congrFun regs .ax)
  · intro offset bound
    change loadWord (getTokenStore ready) .ss offset = loadWord before .ss offset
    have word := fullImage_token_store_caller_word compiled guardPre (show 32768 ≤ (ready.regs .di).toNat by rw [di];omega) bound
    exact word.trans (by simp only [loadWord,memory,segments])
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_buffer_store
