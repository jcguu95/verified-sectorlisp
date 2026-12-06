import SectorLisp.X86.PrintEqFixtureData

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- Bottom-up allocated proper tree for (PRINT (QUOTE EQ)). Child cells
precede parents, and the root is cell3. The one new Evlis cell may be discarded
by the actual return GC. No expected evaluator result is part of the data. -/
def evalPrintEqFixtureHeap : Heap
  | 0 => some (.atom 47,.atom 0)
  | 1 => some (.atom 12,.cell 0)
  | 2 => some (.cell 1,.atom 0)
  | 3 => some (.atom 28,.cell 2)
  | _ => none

def evalPrintEqFixtureHeapBytes : List Nat :=
  [47,0,0,0,12,0,0,128,4,128,0,0,28,0,8,128]

def evalPrintEqFixtureMemory (point : Address) : Byte :=
  if 64512 ≤ point.toNat ∧ point.toNat < 64528 then
    BitVec.ofNat 8 (evalPrintEqFixtureHeapBytes[point.toNat-64512]?.getD 0)
  else if point.toNat=33792 then 80
  else if point.toNat=33793 then 0
  else printEqFixtureMemory point

def evalPrintEqFixtureState : State :=
  {printEqFixtureState with
    regs := fun reg => match reg with
      | .ax => 32780
      | .cx => 32784
      | .si => 0
      | _ => printEqFixtureState.regs reg
    ip := 409
    memory := evalPrintEqFixtureMemory}

def evalPrintEqFixtureSemantic : AssemblyLisp.EvalState :=
  ⟨⟨evalPrintEqFixtureHeap,4⟩,nilAtomicFields,0,printEqFixtureWorld⟩

def evalPrintEqFixtureValue : Value :=
  .cons (.atom 28) (.cons (.cons (.atom 12) (.cons (.atom 47) (.atom 0))) (.atom 0))

theorem eval_print_eq_fixture_image : CodeLoaded evalPrintEqFixtureState := by
  intro offset bound
  have point : (physical (0x7c0 : Word) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have outside : ¬ (64512 ≤ 31744+offset ∧ 31744+offset < 64528) := by omega
  have n33792 : 31744+offset ≠ 33792 := by omega
  have n33793 : 31744+offset ≠ 33793 := by omega
  change (evalPrintEqFixtureMemory (physical (0x7c0 : Word) (BitVec.ofNat 16 offset))).toNat=binaryByte offset
  unfold evalPrintEqFixtureMemory
  simp only [point,if_neg outside,if_neg n33792,if_neg n33793]
  exact print_eq_fixture_image offset bound

theorem eval_print_eq_fixture_heap_bound {address : Nat} {car cdr : Ptr}
    (found : evalPrintEqFixtureHeap address=some (car,cdr)) : address < 4 := by
  cases address with
  | zero => decide
  | succ address =>
    cases address with
    | zero => decide
    | succ address =>
      cases address with
      | zero => decide
      | succ address =>
        cases address with
        | zero => decide
        | succ address => cases found

theorem eval_print_eq_fixture_memory_rep : EvalMemoryRep evalPrintEqFixtureSemantic evalPrintEqFixtureState := by
  have heap : MachineHeap evalPrintEqFixtureState evalPrintEqFixtureHeap 4 := by
    refine ⟨rfl,by decide,rfl,?_,?_,?_⟩
    · intro address car cdr found
      exact eval_print_eq_fixture_heap_bound found
    · intro address car cdr found
      have bound := eval_print_eq_fixture_heap_bound found
      have alternatives : address=0 ∨ address=1 ∨ address=2 ∨ address=3 := by omega
      rcases alternatives with same | same | same | same <;> subst address
      all_goals
        rcases Prod.mk.inj (Option.some.inj found) with ⟨rfl,rfl⟩
        unfold PtrInHeap
        exact ⟨by decide,by decide⟩
    · intro address car cdr found
      have bound := eval_print_eq_fixture_heap_bound found
      have alternatives : address=0 ∨ address=1 ∨ address=2 ∨ address=3 := by omega
      rcases alternatives with same | same | same | same <;> subst address
      all_goals
        rcases Prod.mk.inj (Option.some.inj found) with ⟨rfl,rfl⟩
        unfold MachineCell
        decide
  exact ⟨heap,runtime_nil_atomic_fields (runtimeCode_of_image eval_print_eq_fixture_image) rfl rfl 4,rfl⟩

/-- Every defined cell points strictly backwards in allocation order. -/
theorem eval_print_eq_fixture_ordered :
    ∀ address car cdr, evalPrintEqFixtureHeap address=some (car,cdr) →
      OldPtr address car ∧ OldPtr address cdr := by
  intro address car cdr found
  have bound := eval_print_eq_fixture_heap_bound found
  have alternatives : address=0 ∨ address=1 ∨ address=2 ∨ address=3 := by omega
  rcases alternatives with same | same | same | same <;> subst address
  all_goals
    rcases Prod.mk.inj (Option.some.inj found) with ⟨rfl,rfl⟩
    unfold OldPtr
    exact ⟨by decide,by decide⟩

theorem eval_print_eq_fixture_value :
    Represents evalPrintEqFixtureHeap (.cell 3) evalPrintEqFixtureValue :=
  .cons rfl (.atom 28) (.cons rfl (.cons rfl (.atom 12) (.cons rfl (.atom 47) (.atom 0))) (.atom 0))

theorem eval_print_eq_fixture_atomic_floor :
    ∀ symbol car cdr, evalPrintEqFixtureSemantic.atomicFields symbol=some (car,cdr) →
      symbol+3 < (evalPrintEqFixtureState.regs .sp).toNat-8 := by
  intro symbol car cdr found
  change nilAtomicFields symbol=some (car,cdr) at found
  by_cases zero : symbol=0
  · subst symbol
    decide
  · simp [nilAtomicFields,zero] at found

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_print_eq_fixture_image
#print axioms SectorLisp.X86.eval_print_eq_fixture_heap_bound
#print axioms SectorLisp.X86.eval_print_eq_fixture_memory_rep
#print axioms SectorLisp.X86.eval_print_eq_fixture_ordered
#print axioms SectorLisp.X86.eval_print_eq_fixture_value
#print axioms SectorLisp.X86.eval_print_eq_fixture_atomic_floor
