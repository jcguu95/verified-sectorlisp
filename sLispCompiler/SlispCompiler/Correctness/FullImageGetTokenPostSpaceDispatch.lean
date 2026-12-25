import SlispCompiler.Correctness.FullImageGetTokenPostSpaceTrampoline
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real post-keyboard compare/branch with the current token prefix.
Aided by Muse Spark and Codex. -/
private theorem steps_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (last : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ step (ih last)

/-- Three actual post-keyboard CPU instructions form an empty-event BIOS
trace to label20 or the following CMP AL,41. Current token/DI/full resources
and queue are unchanged at that SAME endpoint. -/
theorem fullCompile_getToken_post_space_dispatch {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 21 = .ok target)
    (entry : before.ip = BitVec.ofNat 16 (target+9)) (tokenRep : TokenPrefixRep before scratch token) :
    ∃ next out, lookupLabel image.labels 20 = .ok next ∧
      RuntimeCore.Steps 3 before out ∧ SectorLisp.X86.BiosExecution 3 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if (readByteReg before .al).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+19)) ∧
      TokenPrefixRep out scratch token ∧ out.memory = before.memory ∧ out.segments = before.segments ∧
      out.regs = before.regs := by
  obtain ⟨first,firstBios,firstPre,firstKeyboard,firstIp,below,memory,segments,regs⟩ :=
    fullCompile_getToken_post_space_compare compiled pre keyboard found entry
  obtain ⟨next,out,nextFound,last,lastBios,lastPre,lastKeyboard,ip,lastMemory,lastSegments,lastRegs,_⟩ :=
    fullCompile_getToken_post_space_trampoline compiled firstPre firstKeyboard found firstIp
  have finalMemory := lastMemory.trans memory
  have finalSegments := lastSegments.trans segments
  have finalRegs := lastRegs.trans regs
  have tokenPost : TokenPrefixRep out scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    rw [finalMemory,finalSegments]
    exact tokenRep.bytes i inside
  have finalIp : out.ip = (if (readByteReg before .al).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+19)) := by
    rw [below] at ip
    simpa using ip
  exact ⟨next,out,nextFound,steps_append (.succ first (.zero _)) last,
    by simpa using bios_execution_append firstBios lastBios,lastPre,lastKeyboard,finalIp,
    tokenPost,finalMemory,finalSegments,finalRegs⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_post_space_dispatch
