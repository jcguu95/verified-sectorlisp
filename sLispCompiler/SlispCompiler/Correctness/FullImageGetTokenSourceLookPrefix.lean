import SlispCompiler.Correctness.FullImageGetTokenLookResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual source READ through the relocated scanner comparison.
Aided by Muse Spark and Codex. -/
private theorem steps_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (last : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih last)

/-- Original source READ reaches native label20's JBE after eight actual
steps. Heap-derived DI, the empty prefix and live initial RAM queue/resources
share the same endpoint; the branch decision uses the current cached DL. -/
theorem fullCompile_getToken_source_look_prefix {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    {environment : Ptr} {world : BiosWorld} {cursor : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGetTokenCallerPre image semantic machine limit reserve environment)
    (keyboard : FullImageKeyboardEnvironment machine world cursor)
    (safe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat) :
    ∃ target, lookupLabel image.labels 9 = .ok target ∧
      lookupLabel image.labels 20 = .ok (target+14) ∧
      let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
      let out := getTokenLoopSpace entered
      ArchitectureCore.Steps 8 machine out ∧
      FullImageExecutionPre image semantic out limit (reserve-2) ∧
      FullImageKeyboardEnvironment out world cursor ∧
      out.ip = BitVec.ofNat 16 (target+18) ∧
      out.regs .di = encodeCell semantic.eval.data.next ∧
      TokenPrefixRep out (32768+4*semantic.eval.data.next) [] ∧
      readByteReg out .al = readByteReg entered .dl ∧
      conditionHolds out.flags .belowOrEqual = decide ((readByteReg entered .dl).toNat ≤ 32) ∧
      out.memory = entered.memory := by
  obtain ⟨target,found,initial,initialPre,initialKeyboard,initialIp,di,tokenRep,label20⟩ :=
    fullCompile_getToken_source_initialization compiled pre keyboard safe
  let entered := getTokenEnter (fullImageGetTokenGuardAfterSkip machine target)
  obtain ⟨look,lookPre,lookKeyboard,lookIp,character,below,memory,diFrame⟩ :=
    fullCompile_getToken_look_compare (before := entered) compiled initialPre initialKeyboard label20 initialIp
  have empty : TokenPrefixRep (getTokenLoopSpace entered) (32768+4*semantic.eval.data.next) [] := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i bound;simp at bound
  exact ⟨target,found,label20,steps_append initial look,lookPre,lookKeyboard,
    by simpa only [Nat.add_assoc] using lookIp,diFrame.trans di,empty,character,below,memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_source_look_prefix
