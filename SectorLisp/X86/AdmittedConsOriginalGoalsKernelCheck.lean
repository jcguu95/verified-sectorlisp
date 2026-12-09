import SectorLisp.X86.AdmittedConsPrefixKernelCheck
import SectorLisp.X86.AdmittedConsTailKernelCheck
import SectorLisp.X86.ApplyConsObservedFirstReturn

namespace SectorLisp.X86.FirmwareAdmittedConsForwardDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedConsPrefixDraft FirmwareAdmittedConsTailDraft

/- NONIMPORT BODY: the exact reviewed CONS17, CONS6 and two-store components
are host dependencies. Public original operand reads derive ConsLayout from
the original parent and one-cell capacity. No raw execution is lifted. -/
theorem compatible_runtime_cons_twentythree
    {Protected : Address → Prop} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve symbol : Nat} {arguments p tail q rest environment : Ptr} {before : State}
    (kind : AssemblyLisp.builtinKind symbol = .cons)
    (first : AssemblyLisp.fetch semantic.eval arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail = some (q,rest))
    (capacity : semantic.eval.data.next+1 < 8192)
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment) :
    AdmittedBiosUntil Protected (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat)
      23 before (cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))))
      semantic.eval.world semantic.eval.world [] := by
  obtain ⟨actualPrefix,code,entry,stack⟩ := cons_prefix17_admitted (Protected := Protected)
    parent.functionWord kind parent.code parent.entry semantic.eval.world
  obtain ⟨rangeLower,rangeUpper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have bounded : symbol ≤ 50 := by omega
  have notAtom : symbol ≠ 50 := by omega
  have control := apply_dispatch_frame false before
  have dispatch := apply_dispatch_tail_frame parent.representation.runtime.evaluation parent.code false
  have dispatchIp := apply_atom_dispatch_ip parent.functionWord (by omega) parent.entry false
  have dispatchWord := (congrFun control.registers .ax).trans parent.functionWord
  have dispatchArguments := (congrFun control.registers .si).trans parent.argumentsWord
  obtain ⟨headerTrace,headerRep,headerCode,headerIp,pWord,pBound,headerFrame,headerExact⟩ :=
    builtin_header_execution dispatch.representation first dispatchWord bounded
      dispatchArguments dispatch.code dispatchIp
  have headerEntry : (builtinHeader4 (applyDispatch false before)).ip = 260 := by
    simpa [notAtom] using headerIp
  have headerWord : (builtinHeader4 (applyDispatch false before)).regs .ax = encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans dispatchWord
  have headerArguments : (builtinHeader4 (applyDispatch false before)).regs .si = encodePtr arguments :=
    (headerFrame.registers .si (by decide)).trans dispatchArguments
  have headerBx : (builtinHeader4 (applyDispatch false before)).regs .bx = 2 :=
    (headerFrame.registers .bx (by decide)).trans ((congrFun control.registers .bx).trans parent.bx)
  have actualOperands := binary_builtin_entry_execution headerRep first second headerWord
    rangeLower rangeUpper headerArguments pWord headerBx headerCode headerEntry
  let consEntry := binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before))
  have consBx : consEntry.regs .bx = 2 := actualOperands.2.frame.bx.trans headerBx
  have headerCs := (congrFun headerFrame.segments .cs).trans ((congrFun control.segments .cs).trans parent.cs)
  have headerSs := (congrFun headerFrame.segments .ss).trans ((congrFun control.segments .ss).trans parent.ss)
  have consCs : consEntry.segments .cs = 0x7c0 := (congrFun actualOperands.2.frame.segments .cs).trans headerCs
  have consSs : consEntry.segments .ss = 0x7c0 := (congrFun actualOperands.2.frame.segments .ss).trans headerSs
  have lower : 512 ≤ (before.regs .sp).toNat := by have original := parent.room.lower; omega
  have consLower : 512 ≤ (consEntry.regs .sp).toNat := by simpa only [consEntry,stack] using lower
  have consUpper : (consEntry.regs .sp).toNat+1 < 32768 := by
    simpa only [consEntry,stack] using parent.room.upper
  have layout := machineHeap_cons_layout actualOperands.2.representation.heap capacity consCs consSs
    consBx consLower consUpper
  obtain ⟨last,core,runtime,finalCode,returned,finalStack⟩ :=
    cons_six_admitted_first_return (Protected := Protected) layout code entry semantic.eval.world
  have lastAtParent : AdmittedBiosUntil Protected
      (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat)
      6 consEntry (cons6 consEntry) semantic.eval.world semantic.eval.world [] := by
    simpa only [stack] using last
  simpa only [List.append_nil] using actualPrefix.append_until lastAtParent

/-- The two ORIGINAL contextual goals retain full allocation, names/cache,
spare RAM, worlds/events and actual models. The universal half accepts every
SAME admitted first return; erasure is used only in the forward direction. -/
theorem compatible_runtime_cons_original_goal_pair
    (readerContext : AssemblyReader.ReaderContext) (printContext : AssemblyPrinter.PrintContext)
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (kind : AssemblyLisp.builtinKind symbol = .cons)
    (first : AssemblyLisp.fetch semantic.eval arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic.eval tail = some (q,rest))
    (capacity : semantic.eval.data.next+1 < 8192) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
      semantic (AssemblyConcrete.runtimeAlloc semantic p q) limit reserve (.atom symbol) arguments environment
      (.cell semantic.eval.data.next) [] ∧
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      semantic (AssemblyConcrete.runtimeAlloc semantic p q) limit reserve (.atom symbol) arguments environment
      (.cell semantic.eval.data.next) [] := by
  constructor
  · intro before parent invariant initial
    have actual := compatible_runtime_cons_twentythree (Protected := Protected) kind first second capacity parent
    let out := cons6 (binaryBuiltinEntryRun (builtinHeader4 (applyDispatch false before)))
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      SectorLisp.X86.runtime_apply_cons_observed_goal readerContext printContext kind first second capacity
        before parent invariant 23 out semantic.eval.world [] (admitted_until_erases actual)
    exact ⟨23,out,semantic.eval.world,[],actual,post,spare,eventSound,worldSound,cpu,bios,
      admitted_until_compatible_new transport actual initial⟩
  · intro before parent invariant initial count actual next actualEvents run
    obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
      SectorLisp.X86.runtime_apply_cons_observed_goal readerContext printContext kind first second capacity
        before parent invariant count actual next actualEvents (admitted_until_erases run)
    exact ⟨post,spare,eventSound,worldSound,cpu,bios,
      admitted_until_compatible_new transport run initial⟩

end SectorLisp.X86.FirmwareAdmittedConsForwardDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsForwardDraft.compatible_runtime_cons_twentythree
#print axioms SectorLisp.X86.FirmwareAdmittedConsForwardDraft.compatible_runtime_cons_original_goal_pair
