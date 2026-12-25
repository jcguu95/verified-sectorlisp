import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.PrintCost
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.EvaluationEffects

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- The reader/evaluator and printer are views of the same concrete instance,
closure store and counter templates. Whole module instantiation still must supply
these equalities; no execution or future state is assumed here. -/
structure EvaluatorPrintBindings (env : EvaluatorRuntime) (printer : ListRuntime) : Prop where
  instEq : printer.inst=env.inst
  funcs : printer.funcs=env.funcs
  fuel : printer.fuelTemplate=env.fuelTemplate
  steps : printer.stepsTemplate=env.stepsTemplate
  count : printer.countTemplate=env.countTemplate

/-- The shared evaluator state supplies the actual printer's entry resources. -/
theorem EvaluatorState.toPrinter {env : EvaluatorRuntime} {printer : ListRuntime}
    {count fuel finish : Nat} {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (bindings : EvaluatorPrintBindings env printer) : ListRuntimeState printer count fuel steps s m := by
  refine ⟨⟨state.funcs.trans bindings.funcs.symm,?_,?_,state.fuelFits,state.memory⟩,?_,state.countFits⟩
  · rw [bindings.fuel]; exact state.fuelLookup
  · rw [bindings.steps]; exact state.stepsLookup
  · rw [bindings.count]; exact state.countLookup

/-- Complete PRINT's derived actual store frame retains every reader/evaluator
field, while the printer supplies its new fuel/steps. No final evaluator state,
cache, pending, frontier, limits, dynamic count or memory frame is an input premise. -/
theorem EvaluatorState.afterPrint {env : EvaluatorRuntime} {printer : ListRuntime}
    {count fuel fuel' finish : Nat} {steps steps' cache pending scratch hits : I32}
    {s out : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (bindings : EvaluatorPrintBindings env printer)
    (printed : ListRuntimeState printer count fuel' steps' out m)
    (frame : PrintStoreFrame s out) :
    EvaluatorState env count fuel' finish steps' cache pending scratch hits out m := by
  refine ⟨⟨⟨printed.funcs.trans bindings.funcs,?_,?_,?_,?_,?_,?_,state.countFits,printed.fuelFits,printed.memory⟩,
    ?_,?_,?_,state.finishBound⟩,?_,?_⟩
  · rw [frame.globals 1 (by decide) (by decide)]; exact state.countLookup
  · rw [←bindings.fuel]; exact printed.fuelLookup
  · rw [←bindings.steps]; exact printed.stepsLookup
  · rw [frame.globals 7 (by decide) (by decide)]; exact state.cacheLookup
  · rw [frame.globals 8 (by decide) (by decide)]; exact state.pendingLookup
  · rw [frame.globals 9 (by decide) (by decide)]; exact state.scratchLookup
  · rw [frame.globals 2 (by decide) (by decide)]; exact state.frontierLookup
  · rw [frame.globals 6 (by decide) (by decide)]; exact state.atomLookup
  · rw [frame.globals 5 (by decide) (by decide)]; exact state.heapLimitLookup
  · rw [frame.globals 0 (by decide) (by decide)]; exact state.initialLookup
  · rw [frame.globals 11 (by decide) (by decide)]; exact state.dynamicLookup

/-- Source PRINT appends only its world output, retaining the original common
atomic/allocated memory representation; actual PRINT does not modify memory. -/
theorem EvalMemory.afterPrint {semantic : AssemblyLisp.EvalState} {m : Memory}
    (memory : EvalMemory semantic m) (requests : List X86.TeletypeRequest) :
    EvalMemory (AssemblyPrinter.printedState semantic requests) m := ⟨memory.toAssocMemory,memory.atomMemory,memory.atoms⟩

/-- The real argument-marker PRINT execution now retains the FULL shared evaluator
state and original memory representation. All name/object/list recursive executions
and the actual global/memory frame are constructed from the finite source certificate.
Apply19 dispatch and final decode are intentionally outside this fragment. -/
theorem evaluation_print_arguments (env : EvaluatorRuntime) (printer : ListRuntime)
    (b : HostBindings) (bindings : EvaluatorPrintBindings env printer)
    (semantic : AssemblyLisp.EvalState) (names : X86.SymbolNames) (m : Memory)
    (memory : EvalMemory semantic m) (printMemory : PrintMemory semantic names m)
    (arguments first : Ptr) (registers out : AssemblyPrinter.PrintRegisters)
    (requests : List X86.TeletypeRequest) (cost : Nat)
    (source : PrintArgumentsCost browserPrintContext semantic names arguments first registers out requests cost)
    (fuel finish : Nat) (steps cache pending scratch hits : I32) (s : StoreRecord) (caller : Frame) (w : HostWorld)
    (state : EvaluatorState env semantic.data.next fuel finish steps cache pending scratch hits s m)
    (instanceEq : caller.inst=env.inst) (enough : cost≤fuel) (noMutations : w.mutations=[])
    (outputRoom : w.output.length+requests.length≤262144) (eventRoom : w.events.length+requests.length≤524288) :
    ∃ actions s' w', BrowserRun b actions ⟨s,caller,argumentsPrintCode arguments first registers,w⟩
      ⟨s',caller,[const32 (registerWord out)],w'⟩ ∧
    EvaluatorState env semantic.data.next (fuel-cost) finish (steps+BitVec.ofNat 32 cost)
      cache pending scratch hits s' m ∧
    EvalMemory (AssemblyPrinter.printedState semantic requests) m ∧
    EvaluationEffects w w' (requests.map X86.BiosEvent.teletype) ∧ PrintStoreFrame s s' := by
  have simulation:=print_arguments_cost_simulation printer b semantic names m printMemory source
  obtain ⟨actions,s',w',run,printed,effects,frame⟩:=simulation.2 fuel steps s caller w
    (state.toPrinter bindings) (instanceEq.trans bindings.instEq.symm) enough noMutations outputRoom eventRoom
  exact ⟨actions,s',w',run,state.afterPrint bindings printed frame,memory.afterPrint requests,
    EvaluationEffects.ofPrint effects,frame⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.toPrinter
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterPrint
#print axioms SectorLisp.WasmBridge.RepairedReader.EvalMemory.afterPrint

#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_print_arguments
