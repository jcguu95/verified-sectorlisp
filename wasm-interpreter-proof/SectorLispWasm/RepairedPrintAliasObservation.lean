import SectorLispWasm.RepairedPrintAliasIdentity

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- A finite original PRINT of the EQ spelling admits both atom3584 and cell9088
in the same source heap, state, cost and events, although typed ATOM/EQ distinguish
these pointers. This is an original source witness, not only a word-arithmetic example. -/
theorem eq_spelling_print_alias_sources (st : AssemblyLisp.EvalState) (names : X86.SymbolNames)
    (arguments environment : Ptr) (different : arguments≠.atom 0)
    (spelling : names 6=some [69,81]) (large : 9088<st.data.next) :
    ∃ out events,
      PrintBuiltinCost browserPrintContext names st arguments (.atom 6) environment out (.atom 3584) events 4 ∧
      PrintBuiltinCost browserPrintContext names st arguments (.atom 6) environment out (.cell 9088) events 4 ∧
      X86.encodePtr (.atom 3584)=X86.encodePtr (.cell 9088) ∧
      AssemblyLisp.atomResult (.atom 3584)≠AssemblyLisp.atomResult (.cell 9088) ∧
      AssemblyLisp.eqResult (.atom 3584) (.atom 3584)≠AssemblyLisp.eqResult (.cell 9088) (.atom 3584) ∧ events.length=2 := by
  let initial : AssemblyPrinter.PrintRegisters := ⟨28,X86.encodePtr environment⟩
  let registers := AssemblyPrinter.nameRegisters [69,81] initial
  let requests := AssemblyPrinter.nameRequests browserPrintContext [69,81]
  have child : PrintArgumentsCost browserPrintContext st names arguments (.atom 6) initial registers requests 4 :=
    .nonempty different (.atom spelling (by simp))
  have ax : registers.ax=3584 := AssemblyPrinter.name_eq_return initial
  refine ⟨AssemblyPrinter.printedState st requests,requests.map X86.BiosEvent.teletype,
    ⟨registers,requests,child,?_,by change 3584<32768;decide,rfl,rfl⟩,
    ⟨registers,requests,child,?_,large,rfl,rfl⟩,by decide,by decide,by decide,rfl⟩
  · exact ax
  · rw [ax];decide

/-- Under the actual raw runtime/memory/name contract, complete native Apply19
PRINT28 prints that same EQ spelling and returns atom3584's word. The unchanged
original source ALSO admits cell9088 for the exact same source execution, state,
I/O and cost. No future run or returned-width assumption is supplied. This does
not claim an initialized whole-program reachability counterexample. -/
theorem raw_print_eq_spelling_alias_observation (env : EvaluatorRuntime) (bounds : ScanBounds)
    (b : HostBindings) (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (arguments tail environment : Ptr)
    (different : arguments≠.atom 0) (spelling : names.spelling 6=some [69,81]) (large : 9088<st.data.next)
    (found : AssemblyLisp.fetch st arguments=some (.atom 6,tail))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (instanceEq : caller.inst=env.inst) (enough : 5≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+2≤262144) (eventRoom : w.events.length+2≤524288) :
    ∃ out events actions s' w',
      PrintBuiltinCost browserPrintContext names.spelling st arguments (.atom 6) environment out (.atom 3584) events 4 ∧
      PrintBuiltinCost browserPrintContext names.spelling st arguments (.atom 6) environment out (.cell 9088) events 4 ∧
      BrowserRun b actions ⟨s,caller,applyCall (.atom 28) arguments environment caller,w⟩
        ⟨s',caller,[const32 3584],w'⟩ ∧
      RawRecordEvaluationState env bounds out names (fuel-5) (steps+5) pending hits s' m dynamic ∧
      EvaluationEffects w w' events := by
  obtain ⟨out,events,atomSource,cellSource,same,atomDifferent,eqDifferent,eventLength⟩ :=
    eq_spelling_print_alias_sources st names.spelling arguments environment different spelling large
  obtain ⟨actions,s',w',run,final,decoded,encoded,effects⟩ := raw_apply_print_alias_word env bounds b printer bindings
    st out names arguments (.atom 6) tail environment (.cell 9088) events 4 cellSource found
    fuel steps pending hits s m caller w dynamic state instanceEq enough noMutations
    (by rw [eventLength];exact outputRoom) (by rw [eventLength];exact eventRoom)
  rw [show (X86.encodePtr (.cell 9088)).setWidth 32=(3584 : I32) from by decide] at run
  exact ⟨out,events,actions,s',w',atomSource,cellSource,by simpa using run,by simpa using final,effects⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eq_spelling_print_alias_sources
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_print_eq_spelling_alias_observation
