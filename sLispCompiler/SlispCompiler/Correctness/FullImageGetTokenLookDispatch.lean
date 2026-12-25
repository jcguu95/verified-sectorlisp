import SlispCompiler.Correctness.FullImageGetTokenLookTrampoline
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Current native scanner dispatch, repeatable with the actual token prefix.
Aided by Muse Spark and Codex. -/
private theorem steps_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih last)

/-- Four real native instructions choose buffer store or keyboard entry.
The current token prefix and DI survive, so later iterations do not reset DI. -/
theorem fullCompile_getToken_look_dispatch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) :
    ∃ next out, lookupLabel image.labels 21 = .ok next ∧
      ArchitectureCore.Steps 4 before out ∧
      FullImageExecutionPre image semantic out limit reserve ∧
      FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+12)) ∧
      readByteReg out .al = readByteReg before .dl ∧
      out.regs .di = before.regs .di ∧ TokenPrefixRep out scratch token ∧
      out.memory = before.memory ∧ out.segments = before.segments := by
  obtain ⟨look,lookPre,lookKeyboard,lookIp,character,below,lookMemory,di⟩ :=
    fullCompile_getToken_look_compare compiled pre keyboard found entry
  let compared := getTokenLoopSpace before
  obtain ⟨next,out,nextFound,branch,branchPre,branchKeyboard,branchIp,memory,segments,regs,_⟩ :=
    fullCompile_getToken_look_trampoline (before := compared) compiled lookPre lookKeyboard found lookIp
  have finalIp : out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+12)) := by
    rw [below] at branchIp
    simpa using branchIp
  have finalCharacter : readByteReg out .al = readByteReg before .dl := by
    simpa only [readByteReg,regs] using character
  have finalMemory := memory.trans lookMemory
  have compareSegments : compared.segments = before.segments := rfl
  have finalSegments := segments.trans compareSegments
  have finalToken : TokenPrefixRep out scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i bound
    rw [finalMemory,finalSegments]
    exact tokenRep.bytes i bound
  exact ⟨next,out,nextFound,steps_append look branch,branchPre,branchKeyboard,finalIp,
    finalCharacter,(congrFun regs .di).trans di,finalToken,finalMemory,finalSegments⟩

/-- Original READ reaches a real native store/keyboard entry in ten steps.
The same endpoint carries original reserve-2 resources, initial queue, heap DI
and empty token prefix, with branch choice derived from current cached DL. -/
theorem fullCompile_getToken_source_dispatch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target next out, lookupLabel image.labels 9 = .ok target ∧
      lookupLabel image.labels 20 = .ok (target+14) ∧ lookupLabel image.labels 21 = .ok next ∧
      let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
      ArchitectureCore.Steps 10 machine out ∧
      FullImageExecutionPre image semantic out limit (reserve-2) ∧
      FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if (readByteReg entered .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+26)) ∧
      out.regs .di = encodeCell semantic.eval.data.next ∧
      TokenPrefixRep out (32768+4*semantic.eval.data.next) [] ∧
      readByteReg out .al = readByteReg entered .dl ∧ out.memory = entered.memory := by
  obtain ⟨target,found,initial,initialPre,initialKeyboard,initialIp,di,tokenRep,label20⟩ :=
    fullCompile_getToken_source_initialization compiled pre keyboard safe
  let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
  obtain ⟨next,out,nextFound,dispatch,dispatchPre,dispatchKeyboard,ip,character,diFrame,preserved,memory,_⟩ :=
    fullCompile_getToken_look_dispatch (before := entered) compiled initialPre initialKeyboard label20 initialIp tokenRep
  exact ⟨target,next,out,found,label20,nextFound,steps_append initial dispatch,dispatchPre,dispatchKeyboard,
    by simpa only [Nat.add_assoc] using ip,diFrame.trans di,preserved,character,memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_look_dispatch
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_dispatch
