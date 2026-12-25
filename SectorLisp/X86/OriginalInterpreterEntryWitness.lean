import SectorLisp.X86.OriginalInterpreterEvalCorrect
import SectorLisp.X86.OriginalFirmwareInhabitedKernelCheck

namespace SectorLisp.X86.OriginalInterpreter.EntryWitness
open AssemblyConcrete FirmwareOriginalTransport

/-- A concrete Eval entry using the existing loaded firmware and a nonempty
keyboard queue. Registers are set for Eval, not the older IP98/BX0 witness. -/
def machine (key : BiosKey) : State :=
  {FirmwareOriginalInhabited.initialState key with
    regs := fun reg => if reg = .sp then 600 else if reg = .bx then 2
      else if reg = .cx then 32768 else 0
    ip := 409}

/-- This witness evaluates NIL with an empty heap and the actual initial name
records. Its partial NIL field view is the existing proved RAM view; this is
an inhabitability check, not a claim of all-program field completeness. -/
def input (key : BiosKey) : RuntimeEvalState :=
  ⟨⟨⟨fun _ => none,0⟩,nilAtomicFields,0,FirmwareOriginalInhabited.initialWorld key⟩,
    initialSymbolRecords,471⟩

def evaluation (policy : StackPolicy) (key : BiosKey) : LispEvaluation :=
  ⟨policy,471,16,input key,input key,.atom 0,.atom 0,.atom 0,[]⟩

theorem code (key : BiosKey) : RuntimeCodeLoaded (machine key) :=
  FirmwareOriginalInhabited.initial_code key

private theorem symbols (key : BiosKey) :
    SymbolScanRep (machine key) 0 initialSymbolRecords 471 := by
  refine ⟨initial_symbol_chain_exact,?_,?_,by decide⟩
  · intro offset name member
    rcases List.mem_map.mp member with ⟨symbol,_,entry⟩
    have offsetEq := congrArg Prod.fst entry
    have nameEq := congrArg Prod.snd entry
    change initialSymbolOffset symbol = offset at offsetEq
    change initialSymbolName symbol = name at nameEq
    rw [←offsetEq,←nameEq]
    refine ⟨runtime_initial_symbol_name (code key) rfl rfl symbol,?_⟩
    cases symbol <;> decide
  · simp [machine,FirmwareOriginalInhabited.initialState,FirmwareOriginalInhabited.initialMemory,physical]

private theorem representation (key : BiosKey) :
    RuntimeSpareRep (input key) (machine key) 471 := by
  refine ⟨⟨⟨?_,runtime_nil_atomic_fields (code key) rfl rfl 0,rfl⟩,symbols key⟩,
    ⟨show 471 ≤ 471 from Nat.le_refl _,by decide,?_⟩⟩
  · refine ⟨rfl,show 0 < 8192 from by decide,rfl,?_,?_,?_⟩
    all_goals intro address car cdr found; cases found
  · intro offset above below
    change 471 ≤ offset at above
    have same : offset = 471 := by omega
    subst offset
    simp [machine,FirmwareOriginalInhabited.initialState,FirmwareOriginalInhabited.initialMemory,physical]

private theorem fields_before (key : BiosKey) :
    ∀ symbol car cdr, (input key).eval.atomicFields symbol = some (car,cdr) → symbol+3 < 471 := by
  intro symbol car cdr found
  by_cases zero : symbol = 0
  · subst symbol; decide
  · simp [input,nilAtomicFields,zero] at found

theorem valid_data (key : BiosKey) : ValidLispData (input key) := by
  refine ⟨?_,Nat.le_refl _,fields_before key⟩
  exact empty_heapInvariant

theorem starts_at_eval (policy : StackPolicy) (key : BiosKey) :
    MachineStartsAtEval (machine key) (evaluation policy key) := by
  refine ⟨⟨representation key,code key,rfl,rfl,rfl,rfl,rfl,?_,rfl,
    show 0 < 32768 from by decide⟩,rfl,rfl,show 0 < 32768 from by decide⟩
  refine ⟨show 512+16 ≤ 600 from by decide,show 600+1 < 32768 from by decide,
    show 471+1 ≤ 600-16 from by decide,?_⟩
  intro symbol car cdr found
  have before := fields_before key symbol car cdr found
  change symbol+3 < 600-16
  omega

/-- All four premises of the readable main theorem hold together for this
single actual machine/source pair, with a nonempty input queue. No main
premise, execution witness or desired postcondition is assumed. -/
theorem joint_hypotheses (policy : StackPolicy) (key : BiosKey) :
    EvaluationFitsResources (evaluation policy key) ∧
    MachineStartsAtEval (machine key) (evaluation policy key) ∧
    ValidLispData (input key) ∧
    CompatibleIO (machine key) (input key).eval.world ∧
    (input key).eval.world.keys ≠ [] := by
  refine ⟨RuntimeEvalResourceBudget.nil _ _,starts_at_eval policy key,valid_data key,
    ?_,by simp [input,FirmwareOriginalInhabited.initialWorld]⟩
  have io := (FirmwareOriginalInhabited.nonempty_compatible key).2.1
  exact ⟨⟨⟨io.keyboard.queue.vector,io.keyboard.queue.loaded,io.keyboard.queue.queue⟩,
    io.keyboard.direction⟩,io.print⟩

/-- Applying the existing full conclusion to the concrete jointly admitted
entry constructs an execution; this is not a replacement for the general main. -/
theorem actual_eval_execution (policy : StackPolicy) (key : BiosKey) :
    ∃ execution,
      ExecutesEval (machine key) (evaluation policy key) execution ∧
      ReturnsExpectedValue (machine key) (evaluation policy key) execution ∧
      PreservesExpectedState (evaluation policy key) execution ∧
      ProducesExpectedIO (machine key) (evaluation policy key) execution := by
  obtain ⟨resources,start,data,io,nonempty⟩ := joint_hypotheses policy key
  exact original_interpreter_eval_correct (evaluation policy key) (machine key) resources start data io

end SectorLisp.X86.OriginalInterpreter.EntryWitness

#print axioms SectorLisp.X86.OriginalInterpreter.EntryWitness.joint_hypotheses
#print axioms SectorLisp.X86.OriginalInterpreter.EntryWitness.actual_eval_execution
