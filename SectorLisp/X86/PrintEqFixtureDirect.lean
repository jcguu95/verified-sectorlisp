import SectorLisp.X86.PrintEqFixtureData
import SectorLisp.X86.ArchitectureCore

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- Canonical executable action of the existing architecture decoder. False
chooses one permitted undefined AF value. INT saves the canonical defined
flag image; IRET reads the real saved bytes. None is a total-function fallback
and is ruled out at every step of the concrete execution below. -/
def printEqDirectAdvance (st : State) : State :=
  match ArchitectureCore.decode (fetch st) with
  | some (.base instruction,length) => RuntimeCore.execute false instruction length st
  | some (.interrupt vector,length) => interruptData st vector length (encodeFlags st.flags)
  | some (.iret,_) => iretData st
  | none => st

def printEqDirectTrace : Nat → State → State
  | 0,st => st
  | count+1,st => printEqDirectTrace count (printEqDirectAdvance st)

def printEqDirectOut := printEqDirectTrace 43 printEqFixtureState

/-- Every recognized canonical action is an actual architecture transition.
No expected state or language result is an input. -/
theorem print_eq_direct_advance_step (st : State)
    (recognized : (ArchitectureCore.decode (fetch st)).isSome=true) :
    ArchitectureCore.Step st (printEqDirectAdvance st) := by
  cases decoded : ArchitectureCore.decode (fetch st) with
  | none => simp [decoded] at recognized
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    cases instruction with
    | base instruction =>
      exact ⟨.base instruction,length,decoded,by
        simpa only [printEqDirectAdvance,decoded] using
          (ArchitectureCore.Action.base false instruction length st)⟩
    | interrupt vector =>
      exact ⟨.interrupt vector,length,decoded,by
        simpa only [printEqDirectAdvance,decoded] using
          (ArchitectureCore.Action.interrupt vector length st (encodeFlags st.flags) (flags_encode_decode st.flags))⟩
    | iret =>
      exact ⟨.iret,length,decoded,by
        simpa only [printEqDirectAdvance,decoded] using (ArchitectureCore.Action.iret length st)⟩

/-- Direct actual-byte proof of the closed 43-step procedure fixture.
Each ordinary decide checks only successful decoding of the concrete current
RAM. The transition comes from the general action lemma, including real
INT/IRET stores/reads. No printer-procedure draft or BIOS result is assumed. -/
theorem print_eq_direct_execution :
    ArchitectureCore.Steps 43 printEqFixtureState printEqDirectOut := by
  change ArchitectureCore.Steps 43 printEqFixtureState (printEqDirectTrace 43 printEqFixtureState)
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

/-- Result words come from the canonical execution's concrete final state,
independently of any source-language PRINT return convention. -/
theorem print_eq_direct_result :
    printEqDirectOut.ip=468 ∧ printEqDirectOut.regs .sp=2050 ∧
    printEqDirectOut.regs .si=50 ∧ printEqDirectOut.regs .ax=BitVec.ofNat 16 3584 := by decide

theorem print_eq_direct_non_nil : printEqDirectOut.regs .ax ≠ encodePtr (.atom 0) := by
  rw [print_eq_direct_result.2.2.2]
  decide

/-- The retained logical rule predicts NIL for this same argument heap.
Only tag correspondence is used; no C/assembly profile equivalence claim. -/
theorem print_eq_direct_logical_nil (cfg : Lisp.Builtins) (tag : cfg.printTag=28) :
    Lisp.Apply cfg printEqFixtureSemantic.data (.atom 28) (.cell 0) (.atom 0)
      printEqFixtureSemantic.data (.atom 0) [.printObject (.atom 47)] := by
  have logical := Lisp.Apply.printObject (cfg := cfg) (st := printEqFixtureSemantic.data)
    (args := .cell 0) (env := .atom 0) (p := .atom 47) (rest := .atom 0) (value := .atom 47)
    rfl (Represents.atom 47)
  simpa only [tag] using logical

/-- Local primitive mismatch: a represented initialized caller has an actual
43-step execution whose result differs from retained logical PRINT's NIL.
This neither proves boot/full-Eval reachability nor verifies physical BIOS.
World/service observations are additional environmental evidence. -/
theorem print_eq_direct_mismatch (cfg : Lisp.Builtins) (tag : cfg.printTag=28) :
    ∃ out : State, EvalMemoryRep printEqFixtureSemantic printEqFixtureState ∧
      ArchitectureCore.Steps 43 printEqFixtureState out ∧
      Lisp.Apply cfg printEqFixtureSemantic.data (.atom 28) (.cell 0) (.atom 0)
        printEqFixtureSemantic.data (.atom 0) [.printObject (.atom 47)] ∧
      out.regs .ax ≠ encodePtr (.atom 0) :=
  ⟨printEqDirectOut,print_eq_fixture_memory_rep,print_eq_direct_execution,
    print_eq_direct_logical_nil cfg tag,print_eq_direct_non_nil⟩

/-- Actual handler-entry snapshots after the two INT instructions in the
canonical trace. The service relation observes these states unchanged, then
the next actual instruction is IRET; no physical BIOS is inferred. -/
def printEqDirectFirstEntered := printEqDirectTrace 19 printEqFixtureState

def printEqDirectSecondEntered := printEqDirectTrace 32 printEqFixtureState

def printEqDirectWorld1 : BiosWorld := ⟨[],[⟨69,0,2⟩]⟩

def printEqDirectWorld2 : BiosWorld := ⟨[],[⟨69,0,2⟩,⟨81,0,2⟩]⟩

theorem print_eq_direct_requests :
    teletypeRequest printEqDirectFirstEntered=⟨69,0,2⟩ ∧
    teletypeRequest printEqDirectSecondEntered=⟨81,0,2⟩ := by decide

theorem print_eq_direct_services :
    BiosService printEqDirectFirstEntered printEqDirectFirstEntered
      printEqFixtureWorld printEqDirectWorld1 (.teletype ⟨69,0,2⟩) ∧
    BiosService printEqDirectSecondEntered printEqDirectSecondEntered
      printEqDirectWorld1 printEqDirectWorld2 (.teletype ⟨81,0,2⟩) := by
  constructor
  · have first := BiosService.teletype (entered := printEqDirectFirstEntered)
      (exited := printEqDirectFirstEntered) printEqFixtureWorld (by decide)
    simpa only [print_eq_direct_requests.1,printEqFixtureWorld,printEqDirectWorld1,List.nil_append,List.cons_append] using first
  · have second := BiosService.teletype (entered := printEqDirectSecondEntered)
      (exited := printEqDirectSecondEntered) printEqDirectWorld1 (by decide)
    simpa only [print_eq_direct_requests.2,printEqDirectWorld1,printEqDirectWorld2,List.nil_append,List.cons_append] using second

/-- Both explicit unchanged service bodies have their real next opcode
IRET at the initialized vector target. The full trace proves those IRET
instructions execute, while these facts connect the service observations. -/
theorem print_eq_direct_handler_entries :
    printEqDirectFirstEntered.segments .cs=0 ∧ printEqDirectFirstEntered.ip=1024 ∧
    ArchitectureCore.decode (fetch printEqDirectFirstEntered)=some (.iret,1) ∧
    printEqDirectSecondEntered.segments .cs=0 ∧ printEqDirectSecondEntered.ip=1024 ∧
    ArchitectureCore.decode (fetch printEqDirectSecondEntered)=some (.iret,1) := by decide

end SectorLisp.X86

#print axioms SectorLisp.X86.print_eq_direct_advance_step
#print axioms SectorLisp.X86.print_eq_direct_execution
#print axioms SectorLisp.X86.print_eq_direct_result
#print axioms SectorLisp.X86.print_eq_direct_non_nil
#print axioms SectorLisp.X86.print_eq_direct_logical_nil
#print axioms SectorLisp.X86.print_eq_direct_mismatch

#print axioms SectorLisp.X86.print_eq_direct_requests
#print axioms SectorLisp.X86.print_eq_direct_services
#print axioms SectorLisp.X86.print_eq_direct_handler_entries
