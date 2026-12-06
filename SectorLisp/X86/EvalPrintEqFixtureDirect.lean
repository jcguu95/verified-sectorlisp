import SectorLisp.X86.EvalPrintEqFixtureData
import SectorLisp.X86.PrintEqFixtureDirect

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

def evalPrintEqFixtureOut := printEqDirectTrace 112 evalPrintEqFixtureState

/-- Direct canonical execution from the real Eval409 entry. Every step
fetches actual initialized/current RAM, and the generic action lemma supplies
real Evlis, Apply, PRINT, INT/IRET and return-GC instructions. Ordinary decide
only checks each current decode; no recursive callee result is a premise.
This is one permitted undefined-AF execution, not general Eval conformance. -/
theorem eval_print_eq_direct_execution :
    ArchitectureCore.Steps 112 evalPrintEqFixtureState evalPrintEqFixtureOut := by
  change ArchitectureCore.Steps 112 evalPrintEqFixtureState (printEqDirectTrace 112 evalPrintEqFixtureState)
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  apply ArchitectureCore.Steps.succ (print_eq_direct_advance_step _ (by decide))
  exact ArchitectureCore.Steps.zero _

/-- The actual caller is the main loop's return80. Evlis allocates one cell;
the real GC returns the frontier to4, preserves the original environment and
returns the actual PRINT result0E00h. No Lisp result is chosen in the fixture. -/
theorem eval_print_eq_direct_result :
    evalPrintEqFixtureOut.ip=80 ∧ evalPrintEqFixtureOut.regs .sp=2050 ∧
    evalPrintEqFixtureOut.regs .cx=32784 ∧ evalPrintEqFixtureOut.regs .dx=0 ∧
    evalPrintEqFixtureOut.regs .ax=BitVec.ofNat 16 3584 := by decide

theorem eval_print_eq_direct_non_nil : evalPrintEqFixtureOut.regs .ax ≠ encodePtr (.atom 0) := by
  rw [eval_print_eq_direct_result.2.2.2.2]
  decide

/-- All sixteen bytes of the four original ordered cells are retained by the
actual Evlis allocation and return GC in this complete fixture execution. -/
theorem eval_print_eq_direct_old_heap_bytes :
    ∀ index : Fin 16, evalPrintEqFixtureOut.memory (BitVec.ofNat 20 (64512+index.val))=
      evalPrintEqFixtureState.memory (BitVec.ofNat 20 (64512+index.val)) := by decide

def evalPrintEqFirstEntered := printEqDirectTrace 65 evalPrintEqFixtureState

def evalPrintEqSecondEntered := printEqDirectTrace 78 evalPrintEqFixtureState

theorem eval_print_eq_direct_requests :
    teletypeRequest evalPrintEqFirstEntered=⟨69,0,2⟩ ∧
    teletypeRequest evalPrintEqSecondEntered=⟨81,0,2⟩ := by decide

theorem eval_print_eq_direct_services :
    BiosService evalPrintEqFirstEntered evalPrintEqFirstEntered
      printEqFixtureWorld printEqDirectWorld1 (.teletype ⟨69,0,2⟩) ∧
    BiosService evalPrintEqSecondEntered evalPrintEqSecondEntered
      printEqDirectWorld1 printEqDirectWorld2 (.teletype ⟨81,0,2⟩) := by
  constructor
  · have first := BiosService.teletype (entered := evalPrintEqFirstEntered)
      (exited := evalPrintEqFirstEntered) printEqFixtureWorld (by decide)
    simpa only [eval_print_eq_direct_requests.1,printEqFixtureWorld,printEqDirectWorld1,List.nil_append] using first
  · have second := BiosService.teletype (entered := evalPrintEqSecondEntered)
      (exited := evalPrintEqSecondEntered) printEqDirectWorld1 (by decide)
    simpa only [eval_print_eq_direct_requests.2,printEqDirectWorld1,printEqDirectWorld2,List.cons_append,List.nil_append] using second

/-- Inhabited full Eval-entry witness with the retained tree representation
and actual non-NIL result. A corresponding logical Eval-NIL derivation,
boot/reader reachability and physical BIOS compatibility remain separate. -/
theorem eval_print_eq_direct_witness :
    ∃ out : State, EvalMemoryRep evalPrintEqFixtureSemantic evalPrintEqFixtureState ∧
      Represents evalPrintEqFixtureHeap (.cell 3) evalPrintEqFixtureValue ∧
      ArchitectureCore.Steps 112 evalPrintEqFixtureState out ∧ out.regs .ax ≠ encodePtr (.atom 0) :=
  ⟨evalPrintEqFixtureOut,eval_print_eq_fixture_memory_rep,eval_print_eq_fixture_value,
    eval_print_eq_direct_execution,eval_print_eq_direct_non_nil⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_print_eq_direct_execution
#print axioms SectorLisp.X86.eval_print_eq_direct_result
#print axioms SectorLisp.X86.eval_print_eq_direct_non_nil
#print axioms SectorLisp.X86.eval_print_eq_direct_old_heap_bytes
#print axioms SectorLisp.X86.eval_print_eq_direct_requests
#print axioms SectorLisp.X86.eval_print_eq_direct_services
#print axioms SectorLisp.X86.eval_print_eq_direct_witness
