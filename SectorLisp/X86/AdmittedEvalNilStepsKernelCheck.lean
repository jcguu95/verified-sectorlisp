import SectorLisp.X86.KeyboardContextTransportKernelCheck
import SectorLisp.X86.RuntimeNilFirstReturnRefinement

namespace SectorLisp.X86.FirmwareAdmittedNilForwardDraft

open ContextualFirmwareDesignDraft

/-- SOURCE ONLY: actual TEST409, nil branch411 and RET468, with the original entry. -/
theorem eval_nil_three_admitted {Protected : Address → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {environment : Ptr} {before : State}
    (parent : RuntimeEvalEntry semantic before limit reserve (.atom 0) environment) :
    AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat)
      3 before (evalAtomNil false before) semantic.eval.world semantic.eval.world [] := by
  have nil : before.regs .ax = 0 := parent.expressionWord.trans (by decide)
  have firstFrame := eval_atom_test_frame false before
  have secondFrame := eval_atom_zero_frame false before
  have code1 : RuntimeCodeLoaded (evalAtomTest false before) := by
    intro index inside
    simpa only [firstFrame.memory,firstFrame.segments] using parent.code index inside
  have code2 : RuntimeCodeLoaded (evalAtomZero false before) := by
    intro index inside
    simpa only [secondFrame.memory,secondFrame.segments] using parent.code index inside
  have zero : (evalAtomTest false before).flags.zero = true :=
    (eval_atom_test_flags false before).1.mpr nil
  have retIp : (evalAtomZero false before).ip = BitVec.ofNat 16 468 := by
    simpa [zero] using eval_atom_zero_ip false parent.entry
  have first : RuntimeCore.Step before (evalAtomTest false before) :=
    ⟨false,eval_atom_site_step parent.code .test parent.entry false⟩
  have second : RuntimeCore.Step (evalAtomTest false before) (evalAtomZero false before) :=
    ⟨false,eval_atom_site_step code1 .nilBranch (eval_atom_test_ip false parent.entry) false⟩
  have third : RuntimeCore.Step (evalAtomZero false before) (evalAtomNil false before) :=
    ⟨false,eval_atom_site_step code2 .ret retIp false⟩
  have post := eval_nil_post parent.representation.runtime.evaluation nil false
  have outside : ∀ {a b : State}, b.memory = a.memory → OutsideInterpreterWriteFrame a b := by
    intro a b same point external
    exact congrFun same point
  have sp1 : (evalAtomTest false before).regs .sp = before.regs .sp :=
    congrFun firstFrame.registers .sp
  have sp2 : (evalAtomZero false before).regs .sp = before.regs .sp :=
    congrFun secondFrame.registers .sp
  have crossed : (before.regs .sp).toNat < ((evalAtomNil false before).regs .sp).toNat := by
    rw [post.stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := parent.room.upper
    omega
  exact .cpu (by omega) first (outside firstFrame.memory)
    (.cpu (by rw [sp1]; omega) second
      (outside (secondFrame.memory.trans firstFrame.memory.symm))
      (.cpu (by rw [sp2]; omega) third
        (outside (post.memory.trans secondFrame.memory.symm)) (.done crossed)))

end SectorLisp.X86.FirmwareAdmittedNilForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedNilForwardDraft.eval_nil_three_admitted
