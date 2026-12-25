import SlispCompiler.Correctness.FullImageGetTokenFinishGuard
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual MOV[DI],BH/XCHG/RET establishes a real NUL token and returns.
Aided by Muse Spark and Codex. -/
def nativeGetTokenReturned (before : State) : State :=
  RuntimeCore.execute false (getTokenSiteInstruction .returned) 1 (nativeGetTokenExchange (getTokenTerminate before))
/-- Actual three-instruction terminal tail preserves the allocated source
heap/cache/code, returns the actual caller word, restores reserve2 and gives
Intern a genuine NUL token. BX2 derives BH0; no NUL is assumed in the prefix. -/
theorem fullCompile_getToken_terminate_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 22 = .ok target) (entry : before.ip = BitVec.ofNat 16 (target+12))
    (tokenRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat)
    (upper : (before.regs .sp).toNat+3 < 32768) :
    let out := nativeGetTokenReturned before
    SectorLisp.X86.BiosExecution 3 before out world world [] ∧
    FullImageExecutionPre image semantic out limit (reserve+2) ∧ FullImageKeyboardEnvironment out world cursor ∧
    ScratchTokenRep out scratch token ∧ out.ip = loadWord before .ss (before.regs .sp) ∧
    out.regs .sp = before.regs .sp+2 ∧ out.regs .di = before.regs .di ∧
    out.regs .ax = before.regs .si ∧ out.regs .si = before.regs .ax ∧
    out.regs .bp = before.regs .bp ∧ readByteReg out .dl = readByteReg before .dl ∧
    (∀ offset : Word, offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset) := by
  obtain ⟨actual,error,actualFound,_,base,_,window⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have storeWindow := congrArg (List.take 2) window
  have exchangeWindow := congrArg (fun bytes : List Byte => (bytes.drop 2).take 1) window
  have retWindow := congrArg (fun bytes : List Byte => (bytes.drop 3).take 1) window
  have storeRelative : target+12-image.layout.codeStart = target-image.layout.codeStart+12 := by omega
  have exchangeRelative : target+14-image.layout.codeStart = target-image.layout.codeStart+14 := by omega
  have retRelative : target+15-image.layout.codeStart = target-image.layout.codeStart+15 := by omega
  have first : RuntimeCore.Step before (getTokenTerminate before) :=
    fullImage_literal_two_runtime_step (b0 := 0x88) (b1 := 0x3d) (by omega)
      (by simpa [List.take_take,storeRelative] using storeWindow)
      pre.nativeCode pre.codeSegment entry (by decide) (by decide) (by intro tail;cases tail <;> rfl)
  have current := pre.token_terminate compiled heapScratch
  have ds : before.segments .ds = 0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have high : 32768 ≤ (before.regs .di).toNat := by omega
  have queue := keyboard.token_terminate ds high
  have storeIp : (getTokenTerminate before).ip = BitVec.ofNat 16 (target+14) := by
    change before.ip+2 = _
    rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 2
  have second : RuntimeCore.Step (getTokenTerminate before) (nativeGetTokenExchange (getTokenTerminate before)) :=
    fullImage_literal_one_runtime_step (b0 := 0x96) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,exchangeRelative,Nat.add_assoc] using exchangeWindow)
      current.nativeCode current.codeSegment storeIp (by decide) (by intro tail;cases tail <;> rfl)
  let exchanged := nativeGetTokenExchange (getTokenTerminate before)
  have exchangedPre := current.token_exchange compiled
  have exchangedQueue := queue.memory_frame (out := exchanged) (by rfl)
  have exchangedIp : exchanged.ip = BitVec.ofNat 16 (target+15) := by
    change (getTokenTerminate before).ip+1 = _
    rw [storeIp]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+14) 1
  let out := nativeGetTokenReturned before
  have third : RuntimeCore.Step exchanged out :=
    fullImage_literal_one_runtime_step (b0 := 0xc3) (by omega)
      (by simpa [List.drop_take,List.take_take,List.drop_drop,retRelative,Nat.add_assoc] using retWindow)
      exchangedPre.nativeCode exchangedPre.codeSegment exchangedIp (by decide) (by intro tail;cases tail <;> rfl)
  have outPre : FullImageExecutionPre image semantic out limit (reserve+2) :=
    exchangedPre.echo_return_control compiled (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) upper (by rfl)
  have outQueue := exchangedQueue.memory_frame (out := out) (by rfl)
  have zero : readByteReg before .bh = 0 := by
    change BitVec.ofNat 8 ((before.regs .bx).toNat/256) = 0
    rw [pre.bx]
    rfl
  have nul := get_token_terminate_token tokenRep destination ds zero
  have tokenPost : ScratchTokenRep out scratch token := ⟨nul.bound,nul.nonzero,nul.bytes,nul.terminator⟩
  have word : loadWord (getTokenTerminate before) .ss (before.regs .sp) = loadWord before .ss (before.regs .sp) :=
    fullImage_token_terminate_caller_word compiled pre high (by omega)
  have outIp : out.ip = loadWord before .ss (before.regs .sp) := word
  refine ⟨bios_execution_base_steps (.succ first (.succ second (.succ third (.zero _)))) world,
    outPre,outQueue,tokenPost,outIp,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro offset bound
  exact fullImage_token_terminate_caller_word compiled pre high bound
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_terminate_return
