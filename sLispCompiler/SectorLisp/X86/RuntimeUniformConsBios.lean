import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.RuntimePureFrames
import SectorLisp.X86.ApplyConsBios
import SectorLisp.AssemblyConcreteEffectProjection

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The full real CONS Apply334 execution preserves both the carried symbol scan
and every inclusive zero spare byte through the shared runtime limit.
Operand reads derive the actual Cons layout, and the existing six-instruction
store proof supplies the allocated evaluator representation and caller post.
No post-allocation name/table representation or child execution is assumed. -/
theorem apply_runtime_cons_spare_bios (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) {runtimeSemantic : RuntimeEvalState}
    {st : State} {symbol limit : Nat} {arguments p tail q rest : Ptr}
    (runtimeRep : RuntimeSpareRep runtimeSemantic st limit)
    (first : AssemblyLisp.fetch runtimeSemantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch runtimeSemantic.eval tail=some (q,rest))
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (word : st.regs .ax=encodePtr (.atom symbol)) (argumentsWord : st.regs .si=encodePtr arguments)
    (room : runtimeSemantic.eval.data.next+1<8192) (bx : st.regs .bx=2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip=334) (dispatchAuxiliary : Bool) :
    let out := cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch dispatchAuxiliary st)))
    BiosExecution 23 st out runtimeSemantic.eval.world runtimeSemantic.eval.world [] ∧
      ApplyProcedurePost runtimeSemantic.eval (AssemblyLisp.alloc runtimeSemantic.eval p q)
        st out (.cell runtimeSemantic.eval.data.next) ∧
      RuntimeSpareRep (runtimeAlloc runtimeSemantic p q) out limit := by
  let semantic := runtimeSemantic.eval
  let rep := runtimeRep.runtime.evaluation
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
  have memory : consEntry.memory=st.memory :=
    (binary_builtin_entry_memory (builtinHeader4 (applyDispatch dispatchAuxiliary st))).trans
      (headerFrame.memory.trans control.memory)
  have segments : consEntry.segments=st.segments :=
    actualOperands.2.frame.segments.trans (headerFrame.segments.trans control.segments)
  have entryRep : RuntimeSpareRep runtimeSemantic consEntry limit :=
    runtime_spare_readonly_rep runtimeRep actualOperands.2.representation memory segments
  have run := apply_car_first_cons_bios (environment := Ptr.atom 0)
    (projectedEffects readerContext printContext) rep first second kind word argumentsWord
    room bx cs ss lower upper code entry dispatchAuxiliary
  exact ⟨run.1,run.2.1,runtime_cons_spare_rep entryRep layout run.2.1.representation⟩

/-- Uniform CONS Apply334 base case executes the real 23 instructions.
Decoded operand reads determine the actual write layout; the four heap bytes
are above the complete protected lower interval. Only one-cell allocation
capacity is an additional resource, with no recursive machine hypothesis. -/
theorem apply_uniform_runtime_cons_bios {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {semantic : RuntimeEvalState}
    {before : State} {limit reserve symbol : Nat} {arguments p tail q rest environment : Ptr}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment)
    (first : AssemblyLisp.fetch semantic.eval arguments=some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail=some (q,rest))
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (capacity : semantic.eval.data.next+1<8192) :
    let out := cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before)))
    BiosExecution 23 before out semantic.eval.world semantic.eval.world [] ∧
      ApplyProcedurePost semantic.eval (runtimeAlloc semantic p q).eval before out (.cell semantic.eval.data.next) ∧
      RuntimeSpareRep (runtimeAlloc semantic p q) out limit ∧
      AssemblyConcrete.Apply readerContext printContext semantic (.atom symbol) arguments environment
        (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) [] := by
  have lower : 512≤(before.regs .sp).toNat := by have h := parent.room.lower; omega
  have run := apply_runtime_cons_spare_bios readerContext printContext parent.representation first second kind
    parent.functionWord parent.argumentsWord capacity parent.bx parent.cs parent.ss lower parent.room.upper
    parent.code parent.entry false
  exact ⟨run.1,run.2.1,run.2.2,AssemblyConcrete.Apply.cons kind first second⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_runtime_cons_spare_bios
#print axioms SectorLisp.X86.apply_uniform_runtime_cons_bios
