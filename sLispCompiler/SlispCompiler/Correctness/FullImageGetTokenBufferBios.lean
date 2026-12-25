import SlispCompiler.Correctness.FullImageGetTokenBufferRuntime
import SlispCompiler.Correctness.FullImageGetTokenBufferStore
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual guarded STOSB/XCHG BIOS execution. Aided by Muse Spark and Codex. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (last : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ step (ih last)
private theorem store_exchange_runtime {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+24))
    (tokenRep : TokenPrefixRep before scratch token) (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65536) (nonzero : readByteReg before .al ≠ 0)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat) :
    RuntimeCore.Steps 2 before (nativeGetTokenExchange (getTokenStore before)) := by
  obtain ⟨actual,error,actualFound,_,base,_,window,_⟩ := fullCompile_getToken_buffer_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have firstWindow := congrArg (List.take 1) window
  have secondWindow := congrArg (fun bytes : List Byte => (bytes.drop 1).take 1) window
  have firstRelative : target+24-image.layout.codeStart = target-image.layout.codeStart+24 := by omega
  have relative : target+25-image.layout.codeStart = target-image.layout.codeStart+24+1 := by omega
  have first : RuntimeCore.Step before (getTokenStore before) :=
    fullImage_literal_one_runtime_step (instruction := getTokenSiteInstruction .store) (b0 := 0xaa) (by omega)
      (by simpa [List.take_take,firstRelative] using firstWindow) pre.nativeCode pre.codeSegment entry
      (by decide) (by intro tail;cases tail <;> rfl)
  obtain ⟨_,storePre,_,_,ip,_⟩ := fullCompile_getToken_store_full compiled pre keyboard found entry tokenRep destination room nonzero heapScratch
  have second : RuntimeCore.Step (getTokenStore before) (nativeGetTokenExchange (getTokenStore before)) :=
    fullImage_literal_one_runtime_step (instruction := getTokenSiteInstruction .exchange) (b0 := 0x96) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,relative] using secondWindow)
      storePre.nativeCode storePre.codeSegment ip (by decide) (by intro tail;cases tail <;> rfl)
  exact .succ first (.succ second (.zero _))

/-- The real five-step guard/store/exchange has the same appended token,
resources and private queue as the architecture result, now with actual BIOS
execution. SP and every low caller word survive the high scratch write. -/
theorem fullCompile_getToken_buffer_bios {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+12))
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat)
    (tokenRep : TokenPrefixRep before scratch token) (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65536) (nonzero : readByteReg before .al ≠ 0)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat) :
    let ready := nativeGetTokenBufferStoreReady before
    let out := nativeGetTokenExchange (getTokenStore ready)
    RuntimeCore.Steps 5 before out ∧ SectorLisp.X86.BiosExecution 5 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      TokenPrefixRep out scratch (token++[readByteReg before .al]) ∧
      lookupLabel image.labels 21 = .ok (target+26) ∧ out.ip = BitVec.ofNat 16 (target+26) ∧
      out.regs .di = before.regs .di+1 ∧ out.regs .ax = before.regs .si ∧ out.regs .si = before.regs .ax ∧
      out.regs .sp = before.regs .sp ∧
      (∀ offset : Word, offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset) := by
  obtain ⟨guard,guardPre,guardQueue,ip,memory,segments,regs⟩ :=
    fullCompile_getToken_buffer_guard_runtime compiled pre keyboard found entry safe
  let ready := nativeGetTokenBufferStoreReady before
  have copied : TokenPrefixRep ready scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    rw [memory,segments]
    exact tokenRep.bytes i inside
  have di : ready.regs .di = before.regs .di := congrFun regs .di
  have character : readByteReg ready .al = readByteReg before .al := by
    unfold readByteReg
    rw [show ready.regs = before.regs from regs]
  have tail := store_exchange_runtime compiled guardPre guardQueue found ip copied (di.trans destination)
    room (by rw [character];exact nonzero) (by rw [di];exact heapScratch)
  have run : RuntimeCore.Steps 5 before (nativeGetTokenExchange (getTokenStore ready)) := runtime_append guard tail
  obtain ⟨_,outPre,outQueue,outToken,nextFound,outIp,outDi,outAx,outSi,caller⟩ :=
    fullCompile_getToken_buffer_store compiled pre keyboard found entry safe tokenRep destination room nonzero heapScratch
  have sp : (nativeGetTokenExchange (getTokenStore ready)).regs .sp = before.regs .sp :=
    (show (nativeGetTokenExchange (getTokenStore ready)).regs .sp = ready.regs .sp from rfl).trans (congrFun regs .sp)
  exact ⟨run,bios_execution_base_steps run world,outPre,outQueue,outToken,nextFound,outIp,outDi,outAx,outSi,sp,caller⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_buffer_bios
