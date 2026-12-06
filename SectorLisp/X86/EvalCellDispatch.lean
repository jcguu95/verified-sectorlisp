import SectorLisp.X86.EvalAtomDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def evalCellDispatch (auxiliary : Bool) (st : State) := evalAtomSymbol auxiliary st

private theorem eval_cell_readonly_code {before after : State} (loaded : RuntimeCodeLoaded before)
    (frame : EvalReadOnly before after) : RuntimeCodeLoaded after := by
  intro i bound
  simpa [frame.memory,frame.segments] using loaded i bound

/-- The same actual TEST/JZ/JNS prefix falls through for encoded cons words.
ZF and SF are defined for every admitted AF, and the input-word interval
supplies the branch facts. -/
theorem eval_cell_test_flags {st : State} (auxiliary : Bool) (high : 32768 ≤ (st.regs .ax).toNat) :
    (evalAtomTest auxiliary st).flags.zero = false ∧ (evalAtomTest auxiliary st).flags.sign = true := by
  constructor
  · cases flag : (evalAtomTest auxiliary st).flags.zero with
    | false => exact flag
    | true =>
      have zero := (eval_atom_test_flags auxiliary st).1.mp flag
      rw [zero] at high
      simp at high
  · cases flag : (evalAtomTest auxiliary st).flags.sign with
    | true => exact flag
    | false =>
      have below := (eval_atom_test_flags auxiliary st).2.mp flag
      omega

theorem eval_cell_dispatch_ip {st : State} (auxiliary : Bool) (entry : st.ip = 409)
    (high : 32768 ≤ (st.regs .ax).toNat) : (evalCellDispatch auxiliary st).ip = 415 := by
  have flags := eval_cell_test_flags auxiliary high
  have zeroIp : (evalAtomZero auxiliary st).ip = 413 := by
    rw [eval_atom_zero_ip auxiliary entry,flags.1]
    rfl
  have sign : (evalAtomZero auxiliary st).flags.sign = true := by
    unfold evalAtomZero
    simp only [evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds]
    rw [flags.1]
    exact flags.2
  unfold evalCellDispatch evalAtomSymbol
  simp only [evalAtomSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,sign]
  rw [zeroIp]
  rfl

theorem eval_cell_dispatch_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (high : 32768 ≤ (st.regs .ax).toNat) (auxiliary : Bool) :
    ArchitectureCore.Steps 3 st (evalCellDispatch auxiliary st) ∧
    (evalCellDispatch auxiliary st).ip = 415 ∧ EvalReadOnly st (evalCellDispatch auxiliary st) := by
  have flags := eval_cell_test_flags auxiliary high
  have firstCode := eval_cell_readonly_code loaded (eval_atom_test_frame auxiliary st)
  have secondCode := eval_cell_readonly_code loaded (eval_atom_zero_frame auxiliary st)
  have secondIp : (evalAtomZero auxiliary st).ip = 413 := by
    rw [eval_atom_zero_ip auxiliary entry,flags.1]
    rfl
  exact ⟨.succ (eval_atom_site_architecture_step loaded .test entry auxiliary)
    (.succ (eval_atom_site_architecture_step firstCode .nilBranch (eval_atom_test_ip auxiliary entry) false)
      (.succ (eval_atom_site_architecture_step secondCode .symbolBranch secondIp false) (.zero _))),
    eval_cell_dispatch_ip auxiliary entry high,eval_atom_symbol_frame auxiliary st⟩

/-- Every observed three-step cell dispatch exposes its actual TEST auxiliary
choice and reaches415, rather than assuming the intended branch as an input. -/
theorem eval_cell_dispatch_actual {st out : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (high : 32768 ≤ (st.regs .ax).toNat) (actual : ArchitectureCore.Steps 3 st out) :
    ∃ auxiliary, out = evalCellDispatch auxiliary st ∧ out.ip = 415 := by
  cases actual with
  | succ first tail =>
    obtain ⟨auxiliary,firstEqual⟩ := eval_atom_site_cases loaded .test entry first
    cases firstEqual
    have firstCode := eval_cell_readonly_code loaded (eval_atom_test_frame auxiliary st)
    cases tail with
    | succ second tail =>
      obtain ⟨secondAuxiliary,secondEqual⟩ := eval_atom_site_cases firstCode .nilBranch
        (eval_atom_test_ip auxiliary entry) second
      have sameSecond := secondEqual.trans (eval_atom_base_action .nilBranch (by decide)
        (evalAtomTest auxiliary st) secondAuxiliary)
      cases sameSecond
      have flags := eval_cell_test_flags auxiliary high
      have secondIp : (evalAtomZero auxiliary st).ip = 413 := by
        rw [eval_atom_zero_ip auxiliary entry,flags.1]
        rfl
      have secondCode := eval_cell_readonly_code loaded (eval_atom_zero_frame auxiliary st)
      cases tail with
      | succ third final =>
        obtain ⟨thirdAuxiliary,thirdEqual⟩ := eval_atom_site_cases secondCode .symbolBranch secondIp third
        cases final
        have same := thirdEqual.trans (eval_atom_base_action .symbolBranch (by decide)
          (evalAtomZero auxiliary st) thirdAuxiliary)
        refine ⟨auxiliary,same,?_⟩
        rw [same]
        exact eval_cell_dispatch_ip auxiliary entry high

/-- Existing heap bounds turn a represented cons expression into the actual
high-word interval needed by TEST; no branch outcome is assumed. -/
theorem eval_cell_word_high {st : State} {heap : Heap} {next address : Nat} {function arguments : Ptr}
    (rep : MachineHeap st heap next) (cell : Lisp.fetch heap (.cell address) = some (function,arguments))
    (word : st.regs .ax = encodePtr (.cell address)) : 32768 ≤ (st.regs .ax).toNat := by
  have bound : address < 8192 := by
    have domain := rep.domain address function arguments cell
    have capacity := rep.capacity
    omega
  rw [word,show encodePtr (.cell address) = encodeCell address from rfl,encodeCell_toNat bound]
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cell_test_flags
#print axioms SectorLisp.X86.eval_cell_dispatch_ip
#print axioms SectorLisp.X86.eval_cell_dispatch_steps
#print axioms SectorLisp.X86.eval_cell_dispatch_actual
#print axioms SectorLisp.X86.eval_cell_word_high
