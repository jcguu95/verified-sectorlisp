import SectorLisp.X86.RuntimeEvalRep
import SectorLisp.X86.ApplyPure
import SectorLisp.X86.ConsSymbolScan

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

private theorem apply_header_memory (auxiliary : Bool) (before : State) :
    (builtinHeader4 (applyDispatch auxiliary before)).memory=before.memory :=
  (builtin_header_frame (applyDispatch auxiliary before)).memory.trans
    (apply_dispatch_frame auxiliary before).memory

/-- Both the comparison prefix and actual operand loads are read-only. -/
theorem binary_builtin_entry_memory (before : State) :
    (binaryBuiltinEntryRun before).memory=before.memory :=
  (binary_arguments_frame (cdrBranch8 before)).memory.trans (binary_builtin_frame before).memory

theorem apply_atom_memory (dispatchAuxiliary testAuxiliary xorAuxiliary : Bool) (before : State) :
    (applyAtomRun dispatchAuxiliary testAuxiliary xorAuxiliary before).memory=before.memory :=
  (atom_tail_frame testAuxiliary xorAuxiliary (builtinHeader4 (applyDispatch dispatchAuxiliary before))).memory.trans
    (apply_header_memory dispatchAuxiliary before)

theorem apply_car_memory (auxiliary : Bool) (before : State) :
    (applyCarRun auxiliary before).memory=before.memory :=
  (car_builtin_return_frame (carBranch6 (builtinHeader4 (applyDispatch auxiliary before)))).memory.trans
    ((car_branch_frame (builtinHeader4 (applyDispatch auxiliary before))).memory.trans
      (apply_header_memory auxiliary before))

theorem apply_cdr_memory (auxiliary : Bool) (before : State) :
    (applyCdrRun auxiliary before).memory=before.memory := by
  have final := car_builtin_return_frame (cdr1 (cdrBranch8 (builtinHeader4 (applyDispatch auxiliary before))))
  have advance : (cdr1 (cdrBranch8 (builtinHeader4 (applyDispatch auxiliary before)))).memory=
      (cdrBranch8 (builtinHeader4 (applyDispatch auxiliary before))).memory := rfl
  exact final.memory.trans (advance.trans
    ((cdr_branch_frame (builtinHeader4 (applyDispatch auxiliary before))).memory.trans
      (apply_header_memory auxiliary before)))

theorem apply_eq_memory (dispatchAuxiliary firstAuxiliary lastAuxiliary : Bool) (before : State) :
    (applyEqRun dispatchAuxiliary firstAuxiliary lastAuxiliary before).memory=before.memory :=
  (eq_tail_frame firstAuxiliary lastAuxiliary
    (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary before)))).memory.trans
      ((binary_builtin_entry_memory (builtinHeader4 (applyDispatch dispatchAuxiliary before))).trans
        (apply_header_memory dispatchAuxiliary before))

/-- CONS's real four-byte writes are above the entire symbol scan. Its
proved evaluator representation combines with that exact footprint to retain
the full carried state, including the frontier empty byte. -/
theorem runtime_cons_rep {semantic : RuntimeEvalState} {before : State} {car cdr : Ptr}
    (rep : RuntimeEvalRep semantic before) (layout : ConsLayout before)
    (evaluation : EvalMemoryRep (AssemblyLisp.alloc semantic.eval car cdr) (cons6 before)) :
    RuntimeEvalRep (runtimeAlloc semantic car cdr) (cons6 before) :=
  ⟨evaluation,cons_symbol_scan rep.symbols layout⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.binary_builtin_entry_memory
#print axioms SectorLisp.X86.apply_atom_memory
#print axioms SectorLisp.X86.apply_car_memory
#print axioms SectorLisp.X86.apply_cdr_memory
#print axioms SectorLisp.X86.apply_eq_memory
#print axioms SectorLisp.X86.runtime_cons_rep
