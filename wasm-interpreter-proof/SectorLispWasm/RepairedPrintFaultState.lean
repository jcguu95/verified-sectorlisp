import SectorLispWasm.RepairedRawPrintHostFailure

namespace SectorLisp.WasmBridge
open Wasm

/-- Every finite prefix of actual PRINT ticks retains all non-counter globals
and every memory instance, including when the next host call fails. -/
theorem print_prefix_frame (env : PrintRuntime) (s : StoreRecord) (fuel used : Nat) (steps : I32) :
    PrintStoreFrame s (printPrefixStore env s fuel steps used) := by
  induction used generalizing s fuel steps with
  | zero => exact PrintStoreFrame.refl s
  | succ used ih => exact (PrintStoreFrame.tick env s fuel steps).trans (ih _ _ _)

/-- The list/count view survives the complete successful prefix and the final
failing name tick, with exact fuel and wrapping step arithmetic. -/
theorem list_print_prefix_state (env : ListRuntime) (s : StoreRecord) (m : Memory)
    (count fuel used : Nat) (steps : I32) (enough : used≤fuel)
    (state : ListRuntimeState env count fuel steps s m) :
    ListRuntimeState env count (fuel-used) (steps+BitVec.ofNat 32 used)
      (printPrefixStore env.toPrintRuntime s fuel steps used) m := by
  refine ⟨print_prefix_state _ _ _ _ _ _ enough state.toPrintRuntimeState,?_,state.countFits⟩
  rw [(print_prefix_frame env.toPrintRuntime s fuel used steps).globals 1 (by decide) (by decide)]
  exact state.countLookup

namespace RepairedReader

/-- Arbitrary PRINT prefixes preserve the FULL raw-record evaluator state:
heap, cache, name bytes/records, limits, pending input, dynamic count and memory.
Only the actual fuel/step counters change; no future state is assumed. -/
theorem RawRecordEvaluationState.afterPrintPrefix {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel used : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer) (enough : used≤fuel) :
    RawRecordEvaluationState env bounds st names (fuel-used) (steps+BitVec.ofNat 32 used)
      pending hits (printPrefixStore printer.toPrintRuntime s fuel steps used) m dynamic := by
  exact ⟨state.runtime.afterPrint bindings
    (list_print_prefix_state printer s m st.data.next fuel used steps enough (state.runtime.toPrinter bindings))
    (print_prefix_frame printer.toPrintRuntime s fuel used steps),
    state.memory,state.nameMemory,state.pages,state.records,state.fields⟩

/-- Apply19's entry tick followed by object34/name33 ticks leaves every raw
field unchanged at the exact failure store. No heap-wide pointer bound is used. -/
theorem RawRecordEvaluationState.afterApplyPrintPrefix {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel used : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer) (enough : used+1≤fuel) :
    RawRecordEvaluationState env bounds st names (fuel-(used+1)) (steps+BitVec.ofNat 32 (used+1))
      pending hits (printPrefixStore printer.toPrintRuntime (scanTickStore env.toScanRuntime s fuel steps)
        (fuel-1) (steps+1) used) m dynamic := by
  have ticked : RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
      (scanTickStore env.toScanRuntime s fuel steps) m dynamic :=
    ⟨state.runtime.afterTick (by omega),state.memory,state.nameMemory,state.pages,state.records,state.fields⟩
  have final:=ticked.afterPrintPrefix printer bindings (used:=used) (by omega)
  have count : fuel-1-used=fuel-(used+1) := by omega
  rw [count,name_steps_add] at final
  exact final

end RepairedReader
end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_prefix_frame
#print axioms SectorLisp.WasmBridge.list_print_prefix_state
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterPrintPrefix
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterApplyPrintPrefix
