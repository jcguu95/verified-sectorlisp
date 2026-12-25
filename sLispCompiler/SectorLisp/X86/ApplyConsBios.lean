import SectorLisp.X86.ApplyCons
import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.BinaryBuiltinRuntime
import SectorLisp.X86.BiosExecution
import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem apply_cons_bios_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Full actual CONS Apply23. Real operand reads derive the Cons entry,
current heap and caller stack derive its store layout, and all six Cons
instructions allocate the semantic cell and return the original caller.
CPU-only execution retains the BIOS world and emits no events. -/
theorem apply_car_first_cons_bios (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .cons)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (dispatchAuxiliary : Bool) :
    let out := cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary st)))
    BiosExecution 23 st out semantic.world semantic.world [] ∧
      ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st out (.cell semantic.data.next) ∧
      AssemblyLisp.CarFirst.Apply effects semantic (.atom symbol) arguments environment
        (AssemblyLisp.alloc semantic p q) (.cell semantic.data.next) [] := by
  obtain ⟨rangeLower,rangeUpper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have bounded : symbol ≤ 50 := by omega
  have notAtom : symbol ≠ 50 := by omega
  have sameTag : symbol = 42 := by
    by_cases equal : symbol = 42
    · exact equal
    · have eqKind : AssemblyLisp.builtinKind symbol = .eq :=
        (AssemblyLisp.builtin_dispatch_cases symbol).2.mpr ⟨by omega,rangeUpper⟩
      rw [eqKind] at kind
      cases kind
  have dispatch := apply_dispatch_tail_frame rep code dispatchAuxiliary
  have control := apply_dispatch_frame dispatchAuxiliary st
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry dispatchAuxiliary
  obtain ⟨headerTrace,headerRep,headerCode,headerIp,pWord,pBound,headerFrame,headerExact⟩ :=
    builtin_header_execution dispatch.representation first (symbol := symbol)
      ((congrFun control.registers .ax).trans word) bounded
      ((congrFun control.registers .si).trans argumentsWord) dispatch.code dispatchIp
  have tailIp : (builtinHeader4 (applyDispatch dispatchAuxiliary st)).ip = 260 := by
    simpa [notAtom] using headerIp
  have tailWord : (builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .ax = encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans ((congrFun control.registers .ax).trans word)
  have tailArguments : (builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .si = encodePtr arguments :=
    (headerFrame.registers .si (by decide)).trans ((congrFun control.registers .si).trans argumentsWord)
  have tailBx : (builtinHeader4 (applyDispatch dispatchAuxiliary st)).regs .bx = 2 :=
    (headerFrame.registers .bx (by decide)).trans ((congrFun control.registers .bx).trans bx)
  have actualOperands := binary_builtin_entry_execution headerRep first second tailWord rangeLower rangeUpper
    tailArguments pWord tailBx headerCode tailIp
  let consEntry := binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary st))
  have consIp : consEntry.ip = 240 := by
    rw [actualOperands.2.entry,sameTag]
    rfl
  have consBx : consEntry.regs .bx = 2 := actualOperands.2.frame.bx.trans tailBx
  have tailCs := (congrFun headerFrame.segments .cs).trans ((congrFun control.segments .cs).trans cs)
  have tailSs := (congrFun headerFrame.segments .ss).trans ((congrFun control.segments .ss).trans ss)
  have consCs := (congrFun actualOperands.2.frame.segments .cs).trans tailCs
  have consSs := (congrFun actualOperands.2.frame.segments .ss).trans tailSs
  have stack : consEntry.regs .sp = st.regs .sp :=
    actualOperands.2.frame.stack.trans ((headerFrame.registers .sp (by decide)).trans dispatch.stack)
  have consLower : 512 ≤ (consEntry.regs .sp).toNat := by rw [stack]; exact lower
  have consUpper : (consEntry.regs .sp).toNat+1 < 32768 := by rw [stack]; exact upper
  have layout := machineHeap_cons_layout actualOperands.2.representation.heap room consCs consSs consBx
    consLower consUpper
  have consRuntime := RuntimeCore.core_steps_lift
    (cons_runtime_steps actualOperands.2.code consIp (cons_space_of_layout layout))
  have runtime := apply_cons_bios_runtime_append
    (apply_builtin_header_runtime word bounded code entry dispatchAuxiliary)
    (apply_cons_bios_runtime_append (binary_builtin_entry_runtime tailWord rangeLower rangeUpper headerCode tailIp)
      consRuntime)
  have bios := bios_execution_base_steps runtime semantic.world
  obtain ⟨existingOut,existingRun,existingPost,logical,allActual⟩ :=
    apply_cons_procedure_refines (environment := environment) effects rep first second kind word argumentsWord
      room bx cs ss lower upper code entry
  exact ⟨bios,allActual (cons6 consEntry) (bios_execution_steps bios),
    AssemblyLisp.CarFirst.Apply.cons kind first second⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_car_first_cons_bios
