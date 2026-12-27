import SectorLispWasm.RepairedPrintAtomRegisters

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

private theorem mapped_atom_marker (sigma : Nat → Nat) (arguments : Ptr) (name : List X86.Byte)
    (environment : Ptr) : atomPrintRegisters (mapPtr sigma arguments) name environment=
      atomPrintRegisters arguments name environment := by
  by_cases empty : arguments=.atom 0
  · subst arguments;rfl
  · have mapped : mapPtr sigma arguments≠.atom 0 := by
      cases arguments with
      | atom symbol => exact empty
      | cell index => intro impossible;cases impossible
    simp only [atomPrintRegisters,ite_eq_right empty,ite_eq_right mapped]

/-- Original finite stable atomic PRINT sources construct complete actual
Apply19/PRINT28 and the SAME precise paired result. Exact atomic zero/one/many
classification derives target AX matching and mapped width for a fitting ORIGINAL
alias. Static name/marker stability and initial representation remain explicit;
no DX agreement, trace, child IH or future target source/run is supplied. -/
theorem paired_precise_print_atom_stable (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {st out : AssemblyLisp.EvalState} {names : SourceNames} {offset : Nat}
    {arguments tail environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments (.atom offset) environment out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (.atom offset,tail)) (fits : PrintResultFits result)
    (stable : ∀ name,names.spelling offset=some name → AtomPrintRegisterStable arguments name)
    (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st out names names result events (cost+1) ceiling
      (fun sigma=>RepairedReader.applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  obtain ⟨name,spelling,outRegisters,targetChild⟩:=paired_print_atom_arguments_registers
    (right:=actual) child sigma
  have stableAX:=atom_print_registers_stable (stable name spelling) environment (mapPtr sigma environment)
  have original : (atomPrintRegisters arguments name environment).ax=X86.encodePtr result := by
    rw [←outRegisters];exact returned
  have small:=stableAX.2
  rw [original] at small
  obtain ⟨symbol,same⟩:=print_small_fitting_result_atom result fits small
  subst result
  have targetReturned : (atomPrintRegisters (mapPtr sigma arguments) name (mapPtr sigma environment)).ax=
      X86.encodePtr (.atom symbol) :=
    (congrArg AssemblyPrinter.PrintRegisters.ax (mapped_atom_marker sigma arguments name (mapPtr sigma environment))).trans
      (stableAX.1.symm.trans original)
  have targetSource : PrintBuiltinCost browserPrintContext names.spelling actual (mapPtr sigma arguments)
      (.atom offset) (mapPtr sigma environment) (AssemblyPrinter.printedState actual requests) (.atom symbol) events cost :=
    ⟨atomPrintRegisters (mapPtr sigma arguments) name (mapPtr sigma environment),requests,
      targetChild,targetReturned,live,rfl,eventEq⟩
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have outputRoom : w.output.length+events.length≤262144 := by
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq];simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom;rw [filtered] at room;omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    actual (AssemblyPrinter.printedState actual requests) names (mapPtr sigma arguments) (.atom offset)
    (mapPtr sigma tail) (mapPtr sigma environment) (.atom symbol) events cost targetSource targetFound
    fuel steps pending hits s m caller w dynamic inputs.state inputs.instanceEq inputs.enough fits
    inputs.noMutations outputRoom eventRoom
  have finalPair:=paired.printed requests
  rw [←outEq] at finalPair
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq];simp [List.filterMap_map,biosInput,Function.comp_def]
  refine ⟨AssemblyPrinter.printedState actual requests,sigma,finalPair,fun _ _=>rfl,actions,s',m,w',
    pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,?_⟩
  exact effects.remainingInput inputs.input (by simp only [AssemblyPrinter.printedState,noInput,List.nil_append])

/-- ORIGINAL NamedPrintCost retains its own metadata and unchanged names boundary
while constructing full precise paired stable atomic PRINT. No refreshed metadata
or global heap-size bound is substituted; original non-fitting aliases and short
DX-dependent branches remain in the unchanged full interpreter scope. -/
theorem paired_precise_evaluation_named_print_atom_stable (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments tail environment result : Ptr} {offset : Nat} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedPrintCost metadata st arguments (.atom offset) environment out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (found : AssemblyLisp.fetch st arguments=some (.atom offset,tail)) (fits : PrintResultFits result)
    (stable : ∀ name,before.spelling offset=some name → AtomPrintRegisterStable arguments name)
    (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (cost+1) ceiling
      (fun sigma=>RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  have symbolEq:=RepairedReader.builtin_print_symbol kind
  subst symbol
  obtain ⟨same,metadataSource,print⟩:=source
  subst after
  exact paired_precise_print_atom_stable env bounds b printer bindings print found fits stable ceiling

/-- ALL original atomic names, including both short DX-dependent branches,
construct complete precise actual Apply19/PRINT28 when the ORIGINAL environment
is a live atom and the original returned alias fits. Name stability, trace shape,
target AX matching and mapped width are not premises; the small raw AX and
unchanged atomic environment derive them. No initialized-reachability claim. -/
theorem paired_precise_print_atomic_environment (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {st out : AssemblyLisp.EvalState} {names : SourceNames} {offset : Nat}
    {arguments tail result : Ptr} {environmentSymbol : Nat} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost browserPrintContext names.spelling st arguments (.atom offset) (.atom environmentSymbol) out result events cost)
    (found : AssemblyLisp.fetch st arguments=some (.atom offset,tail)) (fits : PrintResultFits result)
    (environmentBound : environmentSymbol<32768)
    (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st out names names result events (cost+1) ceiling
      (fun sigma=>RepairedReader.applyCall (.atom 28) (mapPtr sigma arguments) (mapPtr sigma (.atom environmentSymbol))) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  obtain ⟨name,spelling,outRegisters,targetChild⟩:=paired_print_atom_arguments_registers
    (right:=actual) child sigma
  have small:=atom_print_registers_atomic_environment_small arguments name environmentSymbol environmentBound
  have original : (atomPrintRegisters arguments name (.atom environmentSymbol)).ax=X86.encodePtr result := by
    rw [←outRegisters];exact returned
  rw [original] at small
  obtain ⟨symbol,same⟩:=print_small_fitting_result_atom result fits small
  subst result
  have targetReturned : (atomPrintRegisters (mapPtr sigma arguments) name (mapPtr sigma (.atom environmentSymbol))).ax=
      X86.encodePtr (.atom symbol) :=
    (congrArg AssemblyPrinter.PrintRegisters.ax (mapped_atom_marker sigma arguments name (mapPtr sigma (.atom environmentSymbol)))).trans
      original
  have targetSource : PrintBuiltinCost browserPrintContext names.spelling actual (mapPtr sigma arguments)
      (.atom offset) (mapPtr sigma (.atom environmentSymbol)) (AssemblyPrinter.printedState actual requests) (.atom symbol) events cost :=
    ⟨atomPrintRegisters (mapPtr sigma arguments) name (mapPtr sigma (.atom environmentSymbol)),requests,
      targetChild,targetReturned,live,rfl,eventEq⟩
  have targetFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have outputRoom : w.output.length+events.length≤262144 := by
    have filtered : (events.filterMap biosOutput).length=events.length := by
      rw [eventEq];simp [List.filterMap_map,biosOutput,Function.comp_def]
    have room:=inputs.outputRoom;rw [filtered] at room;omega
  have eventRoom : w.events.length+events.length≤524288 := by have room:=inputs.eventRoom;omega
  obtain ⟨actions,s',w',run,state,encoded,effects⟩:=raw_apply_print_result_bounded env bounds b printer bindings
    actual (AssemblyPrinter.printedState actual requests) names (mapPtr sigma arguments) (.atom offset)
    (mapPtr sigma tail) (mapPtr sigma (.atom environmentSymbol)) (.atom symbol) events cost targetSource targetFound
    fuel steps pending hits s m caller w dynamic inputs.state inputs.instanceEq inputs.enough fits
    inputs.noMutations outputRoom eventRoom
  have finalPair:=paired.printed requests
  rw [←outEq] at finalPair
  have noInput : events.filterMap biosInput=[] := by
    rw [eventEq];simp [List.filterMap_map,biosInput,Function.comp_def]
  refine ⟨AssemblyPrinter.printedState actual requests,sigma,finalPair,fun _ _=>rfl,actions,s',m,w',
    pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,Nat.le_refl _,effects,?_⟩
  exact effects.remainingInput inputs.input (by simp only [AssemblyPrinter.printedState,noInput,List.nil_append])

/-- ORIGINAL named atomic PRINT with a live atomic environment retains its
metadata/name boundaries and full precise paired result for every original name,
including empty and one-byte names. Non-fitting aliases and short cell-environment
branches remain in the unchanged full Goal. -/
theorem paired_precise_evaluation_named_print_atomic_environment (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {arguments tail result : Ptr} {environmentSymbol : Nat} {offset : Nat} {events : List X86.BiosEvent} {cost symbol : Nat}
    (source : NamedPrintCost metadata st arguments (.atom offset) (.atom environmentSymbol) out result events cost before after)
    (kind : AssemblyLisp.builtinKind symbol=.print)
    (found : AssemblyLisp.fetch st arguments=some (.atom offset,tail)) (fits : PrintResultFits result)
    (environmentBound : environmentSymbol<32768)
    (ceiling : EvaluationCeiling) :
    PairedPreciseEvaluationSimulation env bounds b st out before after result events (cost+1) ceiling
      (fun sigma=>RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma (.atom environmentSymbol))) := by
  have symbolEq:=RepairedReader.builtin_print_symbol kind
  subst symbol
  obtain ⟨same,metadataSource,print⟩:=source
  subst after
  exact paired_precise_print_atomic_environment env bounds b printer bindings print found fits environmentBound ceiling

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_atom_stable
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_print_atom_stable
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_atomic_environment
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_print_atomic_environment
