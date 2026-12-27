import SectorLispWasm.NamedSourceProperties
import SectorLispWasm.EvaluationCostProperties
import SectorLispWasm.RepairedPrintAliasObservation
import SectorLisp.LispBasic

namespace SectorLisp.WasmBridge.PrintAliasContext
open RepairedReader

/-- The actual initialized ASCII EQ symbol is 47. The earlier symbol6 example
    was a finite arbitrary-spelling witness, not this initialized spelling. -/
theorem eq_print_alias_sources (st : AssemblyLisp.EvalState) (names : X86.SymbolNames)
    (arguments environment : Ptr) (different : arguments≠.atom 0)
    (spelling : names 47=some [69,81]) (large : 9088<st.data.next) :
    ∃ out events,
      PrintBuiltinCost browserPrintContext names st arguments (.atom 47) environment out (.atom 3584) events 4 ∧
      PrintBuiltinCost browserPrintContext names st arguments (.atom 47) environment out (.cell 9088) events 4 ∧ events.length=2 := by
  let initial : AssemblyPrinter.PrintRegisters := ⟨28,X86.encodePtr environment⟩
  let registers := AssemblyPrinter.nameRegisters [69,81] initial
  let requests := AssemblyPrinter.nameRequests browserPrintContext [69,81]
  have child : PrintArgumentsCost browserPrintContext st names arguments (.atom 47) initial registers requests 4 :=
    .nonempty different (.atom spelling (by simp))
  have ax : registers.ax=3584 := AssemblyPrinter.name_eq_return initial
  refine ⟨AssemblyPrinter.printedState st requests,requests.map X86.BiosEvent.teletype,
    ⟨registers,requests,child,?_,by change 3584<32768;decide,rfl,rfl⟩,
    ⟨registers,requests,child,?_,large,rfl,rfl⟩,rfl⟩
  · exact ax
  · rw [ax];decide

private theorem compact_kept_zero {st out : Lisp.State}
    (kept : Lisp.Keeps st out) (fresh : FreshFrom st.heap st.next) :
    C.compactHeap out.heap st.next out.next 0=st.heap := by
  funext address
  by_cases old : address<st.next
  · simpa only [C.compactHeap,old,ite_true] using kept.2 address old
  · simp only [C.compactHeap,old,ite_false,Nat.add_zero]
    rw [fresh address (by omega)]

/-- A stopped original collector discards the temporary suffix while preserving
    the exact entry heap. Both atoms and old cell aliases are original cases. -/
theorem collect_kept_stopped {st out : Lisp.State} {pointer : Ptr}
    (kept : Lisp.Keeps st out) (fresh : FreshFrom st.heap st.next) (old : OldPtr st.next pointer) :
    HeapCollectCost st.next out.heap out.next pointer st.heap st.next pointer 1 := by
  cases pointer with
  | atom symbol =>
    have source : LogicalGcCost out.heap st.next out.heap out.next (.atom symbol)
        ⟨out.heap,out.next,.atom symbol⟩ 1 := .atom _ _ _
    simpa only [Nat.sub_self,Nat.add_zero,mapPtr,compact_kept_zero kept fresh] using HeapCollectCost.run source
  | cell address =>
    have source : LogicalGcCost out.heap st.next out.heap out.next (.cell address)
        ⟨out.heap,out.next,.cell address⟩ 1 := .old _ _ _ old
    simpa only [Nat.sub_self,Nat.add_zero,mapPtr,C.renumber_old _ _ _ old,compact_kept_zero kept fresh] using
      HeapCollectCost.run source

/-- The shell observed after native READ of
    (ATOM (PRINT (QUOTE EQ)) (QUOTE payload)). The payload is never traversed by
    this evaluator context. This premise describes a post-READ heap; it does not
    prove the original source READ of the concrete large input. -/
structure Shell (st : AssemblyLisp.EvalState) (payload : Ptr) : Prop where
  first : st.data.heap 0=some (.atom 47,.atom 0)
  quote : st.data.heap 1=some (.atom 12,.cell 0)
  printArgs : st.data.heap 2=some (.cell 1,.atom 0)
  print : st.data.heap 3=some (.atom 28,.cell 2)
  payloadQuote : st.data.heap (st.data.next-4)=some (.atom 12,.cell (st.data.next-5))
  payloadField : st.data.heap (st.data.next-5)=some (payload,.atom 0)
  tail : st.data.heap (st.data.next-3)=some (.cell (st.data.next-4),.atom 0)
  head : st.data.heap (st.data.next-2)=some (.cell 3,.cell (st.data.next-3))
  root : st.data.heap (st.data.next-1)=some (.atom 50,.cell (st.data.next-2))
  fresh : FreshFrom st.data.heap st.data.next
  large : 9088<st.data.next

/-- The unchanged ORIGINAL named evaluator admits the cell9088 PRINT result,
    then returns NIL through its enclosing ATOM, at exact cost20. All ordinary
    Eval/Evlis/Apply/GC source constructors are built, with no callee/source-run
    premise. Shell and the single unchanged printer-metadata condition remain
    explicit. Original READ reachability and machine correspondence are separate. -/
theorem original_atom_print_alias {metadata : PrimitiveSourceMetadata}
    (st : AssemblyLisp.EvalState) (names : SourceNames) (payload : Ptr)
    (shell : Shell st payload) (spelling : names.spelling 47=some [69,81])
    (printer : metadata.printerNames (AssemblyLisp.alloc st (.atom 47) (.atom 0)) names.spelling) :
    ∃ out events, NamedEvalCost metadata st (.cell (st.data.next-1)) (.atom 0)
      out (.atom 0) events 20 names names ∧ events.length=2 := by
  let initial := AssemblyLisp.alloc st (.atom 47) (.atom 0)
  obtain ⟨printed,events,_,printedSource,eventCount⟩ := eq_print_alias_sources initial names.spelling
    (.cell st.data.next) (.atom 0) (by simp) spelling (by change 9088<st.data.next+1;have large:=shell.large;omega)
  obtain ⟨registers,requests,child,ax,valid,printedEq,eventsEq⟩ := printedSource
  subst printed
  subst events
  let after := AssemblyPrinter.printedState st requests
  have printQuote : NamedEvalCost metadata st (.cell 1) (.atom 0) st (.atom 47) [] 1 names names :=
    .quoted shell.quote shell.first
  have args : NamedEvlisCost metadata st (.cell 2) (.atom 0) initial (.cell st.data.next) [] 4 names names := by
    exact NamedEvlisCost.cons (st:=st) (arguments:=.cell 2) (expression:=.cell 1) (savedTail:=.atom 0) (by simp) shell.printArgs printQuote (.nil st (.atom 0) names)
  have applied : NamedApplyCost metadata initial (.atom 28) (.cell st.data.next) (.atom 0)
      (AssemblyPrinter.printedState initial requests) (.cell 9088)
      (requests.map X86.BiosEvent.teletype) 5 names names := by
    apply NamedApplyCost.print (p:=.atom 47) (rest:=.atom 0) (primitiveCost:=4) (by decide) (by simp [initial,AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write])
    exact ⟨rfl,printer,registers,requests,child,ax,valid,rfl,rfl⟩
  have kept : Lisp.Keeps st.data (AssemblyPrinter.printedState initial requests).data :=
    Lisp.alloc_keeps st.data (.atom 47) (.atom 0)
  have gc := collect_kept_stopped (pointer:=.cell 9088) kept shell.fresh shell.large
  have stateEq : AssemblyLisp.collect (AssemblyPrinter.printedState initial requests) st.data.heap st.data.next=after := by
    cases st
    rfl
  have printedEval : NamedEvalCost metadata st (.cell 3) (.atom 0) after (.cell 9088)
      (requests.map X86.BiosEvent.teletype) 11 names names := by
    have source := NamedEvalCost.application (st:=st) (address:=3) shell.print (by decide) (by decide) args applied gc
    simpa only [List.nil_append,stateEq] using source
  have payloadQuote : NamedEvalCost metadata after (.cell (st.data.next-4)) (.atom 0)
      after payload [] 1 names names := .quoted shell.payloadQuote shell.payloadField
  let tailState := AssemblyLisp.alloc after payload (.atom 0)
  have tailEval : NamedEvlisCost metadata after (.cell (st.data.next-3)) (.atom 0)
      tailState (.cell st.data.next) [] 4 names names := by
    exact NamedEvlisCost.cons (st:=after) (arguments:=.cell (st.data.next-3))
      (expression:=.cell (st.data.next-4)) (savedTail:=.atom 0) (by simp) shell.tail payloadQuote (.nil after (.atom 0) names)
  let valuesState := AssemblyLisp.alloc tailState (.cell 9088) (.cell st.data.next)
  have allArgs : NamedEvlisCost metadata st (.cell (st.data.next-2)) (.atom 0)
      valuesState (.cell (st.data.next+1)) (requests.map X86.BiosEvent.teletype) 17 names names := by
    simpa [valuesState,tailState,after,AssemblyPrinter.printedState,AssemblyLisp.alloc,Lisp.alloc] using
      NamedEvlisCost.cons (st:=st) (arguments:=.cell (st.data.next-2))
        (expression:=.cell 3) (savedTail:=.cell (st.data.next-3)) (by simp) shell.head printedEval tailEval
  have atomApply : NamedApplyCost metadata valuesState (.atom 50) (.cell (st.data.next+1)) (.atom 0)
      valuesState (.atom 0) [] 1 names names := by
    apply NamedApplyCost.atom (p:=.cell 9088) (rest:=.cell st.data.next) (by decide)
    simp [valuesState,tailState,after,AssemblyPrinter.printedState,AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have finalKept : Lisp.Keeps st.data valuesState.data :=
    Lisp.keeps_trans (Lisp.alloc_keeps st.data payload (.atom 0))
      (Lisp.alloc_keeps (Lisp.alloc st.data payload (.atom 0)) (.cell 9088) (.cell st.data.next))
  have finalGc := collect_kept_stopped finalKept shell.fresh (show OldPtr st.data.next (.atom 0) from True.intro)
  have source := NamedEvalCost.application (st:=st) (address:=st.data.next-1) shell.root (by decide) (by decide) allArgs atomApply finalGc
  refine ⟨_,_,by simpa only [List.append_nil] using source,?_⟩
  exact eventCount

/-- Erasing the constructed context gives the unchanged ORIGINAL evaluator
    itself, retaining the noncanonical PRINT choice and ordered events. -/
theorem original_atom_print_alias_erases {metadata : PrimitiveSourceMetadata}
    (st : AssemblyLisp.EvalState) (names : SourceNames) (payload : Ptr)
    (shell : Shell st payload) (spelling : names.spelling 47=some [69,81])
    (printer : metadata.printerNames (AssemblyLisp.alloc st (.atom 47) (.atom 0)) names.spelling) :
    ∃ out events, AssemblyLisp.Eval (originalPrimitiveEffects metadata)
      st (.cell (st.data.next-1)) (.atom 0) out (.atom 0) events ∧
      NamedEvalCost metadata st (.cell (st.data.next-1)) (.atom 0) out (.atom 0) events 20 names names ∧
      events.length=2 := by
  obtain ⟨out,events,source,count⟩ := original_atom_print_alias st names payload shell spelling printer
  exact ⟨out,events,eval_cost_erases (original_primitive_cost_spec metadata)
    (named_eval_cost_erases source),source,count⟩

end SectorLisp.WasmBridge.PrintAliasContext
#print axioms SectorLisp.WasmBridge.PrintAliasContext.eq_print_alias_sources
#print axioms SectorLisp.WasmBridge.PrintAliasContext.collect_kept_stopped
#print axioms SectorLisp.WasmBridge.PrintAliasContext.original_atom_print_alias

#print axioms SectorLisp.WasmBridge.PrintAliasContext.original_atom_print_alias_erases
