import SectorLispWasm.RepairedEvalHeapInvariant
import SectorLispWasm.PrimitiveCostConcrete

namespace SectorLisp.WasmBridge

/- Erase every finite executable car-first source derivation to the original
fixed-assembly specification, with the SAME final state, pointer and I/O.
No certified cost tree, resource bound or metadata-coherence oracle is assumed.
This is inclusion in the original mixed-order relation; it does not identify
other permitted allocation orders or prove actual-WASM execution. -/
theorem car_first_eval_original {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Eval effects st expression environment out result events) :
    AssemblyLisp.Eval effects st expression environment out result events := by
  refine AssemblyLisp.CarFirst.Eval.rec
    (motive_1:=fun st expression environment out result events _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol <;> assumption
  · intros
    apply AssemblyLisp.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.Eval.application
    all_goals first | assumption | (apply AssemblyLisp.car_first_heap_collect_erases; assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.Apply.anonymous <;> assumption
  · intros
    apply AssemblyLisp.Apply.resolve <;> assumption
  · intros
    apply AssemblyLisp.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.Apply.read <;> assumption
  · intros
    apply AssemblyLisp.Apply.print <;> assumption

theorem car_first_evlis_original {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Evlis effects st expression environment out result events) :
    AssemblyLisp.Evlis effects st expression environment out result events := by
  refine AssemblyLisp.CarFirst.Evlis.rec
    (motive_1:=fun st expression environment out result events _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol <;> assumption
  · intros
    apply AssemblyLisp.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.Eval.application
    all_goals first | assumption | (apply AssemblyLisp.car_first_heap_collect_erases; assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.Apply.anonymous <;> assumption
  · intros
    apply AssemblyLisp.Apply.resolve <;> assumption
  · intros
    apply AssemblyLisp.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.Apply.read <;> assumption
  · intros
    apply AssemblyLisp.Apply.print <;> assumption

theorem car_first_evcon_original {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Evcon effects st expression environment out result events) :
    AssemblyLisp.Evcon effects st expression environment out result events := by
  refine AssemblyLisp.CarFirst.Evcon.rec
    (motive_1:=fun st expression environment out result events _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol <;> assumption
  · intros
    apply AssemblyLisp.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.Eval.application
    all_goals first | assumption | (apply AssemblyLisp.car_first_heap_collect_erases; assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.Apply.anonymous <;> assumption
  · intros
    apply AssemblyLisp.Apply.resolve <;> assumption
  · intros
    apply AssemblyLisp.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.Apply.read <;> assumption
  · intros
    apply AssemblyLisp.Apply.print <;> assumption

theorem car_first_apply_original {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Apply effects st function arguments environment out result events) :
    AssemblyLisp.Apply effects st function arguments environment out result events := by
  refine AssemblyLisp.CarFirst.Apply.rec
    (motive_1:=fun st expression environment out result events _=>AssemblyLisp.Eval effects st expression environment out result events)
    (motive_2:=fun st expression environment out result events _=>AssemblyLisp.Evlis effects st expression environment out result events)
    (motive_3:=fun st expression environment out result events _=>AssemblyLisp.Evcon effects st expression environment out result events)
    (motive_4:=fun st function arguments environment out result events _=>AssemblyLisp.Apply effects st function arguments environment out result events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intros
    exact AssemblyLisp.Eval.nil _ _
  · intros
    apply AssemblyLisp.Eval.symbol <;> assumption
  · intros
    apply AssemblyLisp.Eval.quoted <;> assumption
  · intros
    apply AssemblyLisp.Eval.conditional <;> assumption
  · intros
    apply AssemblyLisp.Eval.application
    all_goals first | assumption | (apply AssemblyLisp.car_first_heap_collect_erases; assumption)
  · intros
    exact AssemblyLisp.Evlis.nil _ _
  · intros
    apply AssemblyLisp.Evlis.cons <;> assumption
  · intros
    apply AssemblyLisp.Evcon.selected <;> assumption
  · intros
    apply AssemblyLisp.Evcon.skipped <;> assumption
  · intros
    apply AssemblyLisp.Apply.anonymous <;> assumption
  · intros
    apply AssemblyLisp.Apply.resolve <;> assumption
  · intros
    apply AssemblyLisp.Apply.eq <;> assumption
  · intros
    apply AssemblyLisp.Apply.cons <;> assumption
  · intros
    apply AssemblyLisp.Apply.atom <;> assumption
  · intros
    apply AssemblyLisp.Apply.car <;> assumption
  · intros
    apply AssemblyLisp.Apply.cdr <;> assumption
  · intros
    apply AssemblyLisp.Apply.read <;> assumption
  · intros
    apply AssemblyLisp.Apply.print <;> assumption

/-- Every finite car-first Eval has an original source-only cost annotation.
The named/certified annotation and actual machine obligations remain separate. -/
theorem car_first_eval_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvalCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st expression environment out result events cost :=
  original_eval_cost_exists metadata (car_first_eval_original source)

/-- Every finite car-first Evlis has an original source-only cost annotation.
The named/certified annotation and actual machine obligations remain separate. -/
theorem car_first_evlis_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Evlis (originalPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvlisCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st expression environment out result events cost :=
  original_evlis_cost_exists metadata (car_first_evlis_original source)

/-- Every finite car-first Evcon has an original source-only cost annotation.
The named/certified annotation and actual machine obligations remain separate. -/
theorem car_first_evcon_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Evcon (originalPrimitiveEffects metadata) st expression environment out result events) :
    ∃ cost, EvconCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st expression environment out result events cost :=
  original_evcon_cost_exists metadata (car_first_evcon_original source)

/-- Every finite car-first Apply has an original source-only cost annotation.
The named/certified annotation and actual machine obligations remain separate. -/
theorem car_first_apply_cost_exists (metadata : PrimitiveSourceMetadata)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.CarFirst.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events) :
    ∃ cost, ApplyCost (originalPrimitiveEffects metadata) (originalPrimitiveCosts metadata)
      st function arguments environment out result events cost :=
  original_apply_cost_exists metadata (car_first_apply_original source)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.car_first_eval_original
#print axioms SectorLisp.WasmBridge.car_first_eval_cost_exists
#print axioms SectorLisp.WasmBridge.car_first_evlis_original
#print axioms SectorLisp.WasmBridge.car_first_evlis_cost_exists
#print axioms SectorLisp.WasmBridge.car_first_evcon_original
#print axioms SectorLisp.WasmBridge.car_first_evcon_cost_exists
#print axioms SectorLisp.WasmBridge.car_first_apply_original
#print axioms SectorLisp.WasmBridge.car_first_apply_cost_exists
