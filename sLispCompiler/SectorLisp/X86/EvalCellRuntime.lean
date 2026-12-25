import SectorLisp.X86.EvalCellHeader

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The actual cell dispatch is CPU-only for either TEST AF. -/
theorem eval_cell_dispatch_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409)
    (high : 32768 ≤ (st.regs .ax).toNat) (auxiliary : Bool) :
    RuntimeCore.Steps 3 st (evalCellDispatch auxiliary st) := by
  have flags := eval_cell_test_flags auxiliary high
  have firstFrame := eval_atom_test_frame auxiliary st
  have secondFrame := eval_atom_zero_frame auxiliary st
  have firstCode : RuntimeCodeLoaded (evalAtomTest auxiliary st) := by
    intro i bound
    simpa [firstFrame.memory,firstFrame.segments] using loaded i bound
  have secondCode : RuntimeCodeLoaded (evalAtomZero auxiliary st) := by
    intro i bound
    simpa [secondFrame.memory,secondFrame.segments] using loaded i bound
  have secondIp : (evalAtomZero auxiliary st).ip = 413 := by
    rw [eval_atom_zero_ip auxiliary entry,flags.1]
    rfl
  exact .succ ⟨auxiliary,eval_atom_site_step loaded .test entry auxiliary⟩
    (.succ ⟨false,eval_atom_site_step firstCode .nilBranch (eval_atom_test_ip auxiliary entry) false⟩
      (.succ ⟨false,eval_atom_site_step secondCode .symbolBranch secondIp false⟩ (.zero _)))

/-- Four actual operator/arguments instructions, including immediate CMP,
execute without firmware or observable events. -/
theorem eval_cell_header_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 415) :
    RuntimeCore.Steps 4 st (evalCell4 st) := by
  have firstCode : RuntimeCodeLoaded (evalCell1 st) := loaded
  have secondCode : RuntimeCodeLoaded (evalCell2 st) := firstCode
  have thirdCode : RuntimeCodeLoaded (evalCell3 st) := secondCode
  have ips : (evalCell1 st).ip = 416 ∧ (evalCell2 st).ip = 417 ∧ (evalCell3 st).ip = 420 := by
    eval_cell_simp
    rw [entry]
    decide
  exact .succ ⟨false,eval_cell_site_step loaded .expression entry false⟩
    (.succ ⟨false,eval_cell_site_step firstCode .operator ips.1 false⟩
      (.succ ⟨false,eval_cell_site_step secondCode .quoteCompare ips.2.1 false⟩
        (.succ ⟨false,eval_cell_site_step thirdCode .arguments ips.2.2 false⟩ (.zero _))))

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cell_dispatch_runtime
#print axioms SectorLisp.X86.eval_cell_header_runtime
