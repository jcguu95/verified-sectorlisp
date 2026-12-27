import SectorLispWasm.RepairedOriginalSourceHeapGrowth
import SectorLispWasm.RepairedRecordNodeResources

namespace SectorLisp.WasmBridge

/-- A complete application source tick budget supplies both child-call heap
budgets, the GC temporary copy-space bound and its compacted frontier bound.
The original mixed-order source GC and exact child states/costs are retained. -/
theorem original_application_source_budgets {metadata : PrimitiveSourceMetadata}
    {st st1 st2 : AssemblyLisp.EvalState} {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next ceiling : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : NamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : NamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next + (1+firstCost+secondCost+gcCost) ≤ ceiling) :
    st.data.next + firstCost ≤ ceiling ∧ st1.data.next + secondCost ≤ ceiling ∧
      st2.data.next + gcCost ≤ ceiling ∧ st2.data.next + (next-st.data.next) ≤ ceiling ∧ next ≤ ceiling := by
  have first := original_named_evlis_heap_growth head
  have second := original_named_apply_heap_growth tail
  obtain ⟨lower,upper,copy⟩ := heap_collect_copy_space gc
  unfold RecordHeapGrowth at first second
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩


/-- A complete application source tick budget supplies both child-call heap
budgets, the GC temporary copy-space bound and its compacted frontier bound.
The original mixed-order source GC and exact child states/costs are retained. -/
theorem original_application_core_source_budgets {metadata : PrimitiveSourceMetadata}
    {st st1 st2 : AssemblyLisp.EvalState} {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next ceiling : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : NamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : NamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next + (firstCost+secondCost+gcCost) ≤ ceiling) :
    st.data.next + firstCost ≤ ceiling ∧ st1.data.next + secondCost ≤ ceiling ∧
      st2.data.next + gcCost ≤ ceiling ∧ st2.data.next + (next-st.data.next) ≤ ceiling ∧ next ≤ ceiling := by
  have first := original_named_evlis_heap_growth head
  have second := original_named_apply_heap_growth tail
  obtain ⟨lower,upper,copy⟩ := heap_collect_copy_space gc
  unfold RecordHeapGrowth at first second
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩


/-- A single entry tick budget and final atom frontier supply both endpoint
resources. No final heap resource is a premise. -/
private theorem resources_from_growth {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {cost : Nat} {before after : SourceNames}
    (growth : RecordHeapGrowth st out cost) (extension : SourceNamesExtension before after)
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : after.finish ≤ ceiling.atoms) :
    SourceNodeResources ceiling st before ∧ SourceNodeResources ceiling out after := by
  obtain ⟨added,records,frontier⟩ := extension
  exact ⟨⟨by omega,by omega⟩,⟨by unfold RecordHeapGrowth at growth;omega,atoms⟩⟩

/-- Construct Eval endpoint resources from its source cost and final names.
The full source annotation, encoding and GC/PRINT duties remain separate. -/
theorem original_eval_node_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvalCost metadata st expression environment out result events cost before after)
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : after.finish ≤ ceiling.atoms) :
    SourceNodeResources ceiling st before ∧ SourceNodeResources ceiling out after :=
  resources_from_growth (original_named_eval_heap_growth source)
    (named_eval_cost_extension source) budget atoms

/-- Construct Evlis endpoint resources from its source cost and final names.
The full source annotation, encoding and GC/PRINT duties remain separate. -/
theorem original_evlis_node_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvlisCost metadata st arguments environment out result events cost before after)
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : after.finish ≤ ceiling.atoms) :
    SourceNodeResources ceiling st before ∧ SourceNodeResources ceiling out after :=
  resources_from_growth (original_named_evlis_heap_growth source)
    (named_evlis_cost_extension source) budget atoms

/-- Construct Evcon endpoint resources from its source cost and final names.
The full source annotation, encoding and GC/PRINT duties remain separate. -/
theorem original_evcon_node_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedEvconCost metadata st clauses environment out result events cost before after)
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : after.finish ≤ ceiling.atoms) :
    SourceNodeResources ceiling st before ∧ SourceNodeResources ceiling out after :=
  resources_from_growth (original_named_evcon_heap_growth source)
    (named_evcon_cost_extension source) budget atoms

/-- Construct Apply endpoint resources from its source cost and final names.
The full source annotation, encoding and GC/PRINT duties remain separate. -/
theorem original_apply_node_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat} {before after : SourceNames}
    (source : NamedApplyCost metadata st function arguments environment out result events cost before after)
    (budget : st.data.next + cost ≤ ceiling.heap) (atoms : after.finish ≤ ceiling.atoms) :
    SourceNodeResources ceiling st before ∧ SourceNodeResources ceiling out after :=
  resources_from_growth (original_named_apply_heap_growth source)
    (named_apply_cost_extension source) budget atoms

/-- The parent's total cost supplies both recursive child budgets and
resources, including the final Evlis allocation. No child or final heap bound is assumed. -/
theorem original_evlis_cons_source_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st st1 st2 : AssemblyLisp.EvalState} {expression environment savedTail value values : Ptr}
    {ev1 ev2 : List X86.BiosEvent} {firstCost secondCost : Nat} {before middle after : SourceNames}
    (head : NamedEvalCost metadata st expression environment st1 value ev1 firstCost before middle)
    (tail : NamedEvlisCost metadata st1 savedTail environment st2 values ev2 secondCost middle after)
    (budget : st.data.next + (2+firstCost+secondCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    st.data.next + firstCost ≤ ceiling.heap ∧ st1.data.next + secondCost ≤ ceiling.heap ∧
      middle.finish ≤ ceiling.atoms ∧ SourceNodeResources ceiling st1 middle ∧
      SourceNodeResources ceiling st2 after ∧ SourceNodeResources ceiling (AssemblyLisp.alloc st2 value values) after := by
  have growth := original_named_eval_heap_growth head
  have growthTail := original_named_evlis_heap_growth tail
  obtain ⟨added,records,frontier⟩ := named_evlis_cost_extension tail
  have firstBudget : st.data.next + firstCost ≤ ceiling.heap := by omega
  have secondBudget : st1.data.next + secondCost ≤ ceiling.heap := by unfold RecordHeapGrowth at growth;omega
  have middleAtoms : middle.finish ≤ ceiling.atoms := by omega
  have firstResources := original_eval_node_resources head firstBudget middleAtoms
  have secondResources := original_evlis_node_resources tail secondBudget atoms
  refine ⟨firstBudget,secondBudget,middleAtoms,firstResources.2,secondResources.2,?_⟩
  exact ⟨by dsimp only [AssemblyLisp.alloc,Lisp.alloc];unfold RecordHeapGrowth at growth growthTail;omega,atoms⟩

/-- The parent's total cost supplies both recursive child budgets and
resources, including the final Evcon return. No child or final heap bound is assumed. -/
theorem original_evcon_selected_source_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st st1 st2 : AssemblyLisp.EvalState} {test environment body predicate result : Ptr}
    {ev1 ev2 : List X86.BiosEvent} {firstCost secondCost : Nat} {before middle after : SourceNames}
    (head : NamedEvalCost metadata st test environment st1 predicate ev1 firstCost before middle)
    (tail : NamedEvalCost metadata st1 body environment st2 result ev2 secondCost middle after)
    (budget : st.data.next + (1+firstCost+secondCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    st.data.next + firstCost ≤ ceiling.heap ∧ st1.data.next + secondCost ≤ ceiling.heap ∧
      middle.finish ≤ ceiling.atoms ∧ SourceNodeResources ceiling st1 middle ∧
      SourceNodeResources ceiling st2 after ∧ SourceNodeResources ceiling st2 after := by
  have growth := original_named_eval_heap_growth head
  have growthTail := original_named_eval_heap_growth tail
  obtain ⟨added,records,frontier⟩ := named_eval_cost_extension tail
  have firstBudget : st.data.next + firstCost ≤ ceiling.heap := by omega
  have secondBudget : st1.data.next + secondCost ≤ ceiling.heap := by unfold RecordHeapGrowth at growth;omega
  have middleAtoms : middle.finish ≤ ceiling.atoms := by omega
  have firstResources := original_eval_node_resources head firstBudget middleAtoms
  have secondResources := original_eval_node_resources tail secondBudget atoms
  refine ⟨firstBudget,secondBudget,middleAtoms,firstResources.2,secondResources.2,?_⟩
  exact secondResources.2

/-- The parent's total cost supplies both recursive child budgets and
resources, including the final Evcon return. No child or final heap bound is assumed. -/
theorem original_evcon_skipped_source_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st st1 st2 : AssemblyLisp.EvalState} {test environment tail predicate result : Ptr}
    {ev1 ev2 : List X86.BiosEvent} {firstCost secondCost : Nat} {before middle after : SourceNames}
    (head : NamedEvalCost metadata st test environment st1 predicate ev1 firstCost before middle)
    (tail : NamedEvconCost metadata st1 tail environment st2 result ev2 secondCost middle after)
    (budget : st.data.next + (1+firstCost+secondCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    st.data.next + firstCost ≤ ceiling.heap ∧ st1.data.next + secondCost ≤ ceiling.heap ∧
      middle.finish ≤ ceiling.atoms ∧ SourceNodeResources ceiling st1 middle ∧
      SourceNodeResources ceiling st2 after ∧ SourceNodeResources ceiling st2 after := by
  have growth := original_named_eval_heap_growth head
  have growthTail := original_named_evcon_heap_growth tail
  obtain ⟨added,records,frontier⟩ := named_evcon_cost_extension tail
  have firstBudget : st.data.next + firstCost ≤ ceiling.heap := by omega
  have secondBudget : st1.data.next + secondCost ≤ ceiling.heap := by unfold RecordHeapGrowth at growth;omega
  have middleAtoms : middle.finish ≤ ceiling.atoms := by omega
  have firstResources := original_eval_node_resources head firstBudget middleAtoms
  have secondResources := original_evcon_node_resources tail secondBudget atoms
  refine ⟨firstBudget,secondBudget,middleAtoms,firstResources.2,secondResources.2,?_⟩
  exact secondResources.2

/-- Pairlis and the body share the parent's budget. The constructed binding
state and body return resources require no post-binding heap bound. -/
theorem original_anonymous_apply_source_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st st2 : AssemblyLisp.EvalState} {st1 : Lisp.State}
    {parameters arguments environment extended body result : Ptr}
    {events : List X86.BiosEvent} {bindingCost childCost : Nat} {before after : SourceNames}
    (binding : PairlisCost st.data parameters arguments environment st1 extended bindingCost)
    (child : NamedEvalCost metadata {st with data:=st1} body extended st2 result events childCost before after)
    (budget : st.data.next + (1+bindingCost+childCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    st1.next + childCost ≤ ceiling.heap ∧ st1.next ≤ ceiling.heap ∧
      SourceNodeResources ceiling {st with data:=st1} before ∧ SourceNodeResources ceiling st2 after := by
  have growth := pairlis_heap_growth binding
  have bodyBudget : st1.next + childCost ≤ ceiling.heap := by omega
  have resources := original_eval_node_resources child bodyBudget atoms
  exact ⟨bodyBudget,by omega,resources.1,resources.2⟩

/-- The application parent budget and final name frontier supply resources
at both actual child returns. The GC temporary capacity is derived separately from the same budget;
no source-copy identity compatibility is required by these resources. -/
theorem original_application_child_source_resources {metadata : PrimitiveSourceMetadata} {ceiling : EvaluationCeiling}
    {st st1 st2 : AssemblyLisp.EvalState} {arguments function environment values result root : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent} {firstCost secondCost gcCost next : Nat}
    {before middle after : SourceNames} {heap : Heap}
    (head : NamedEvlisCost metadata st arguments environment st1 values firstEvents firstCost before middle)
    (tail : NamedApplyCost metadata st1 function values environment st2 result secondEvents secondCost middle after)
    (gc : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (budget : st.data.next + (1+firstCost+secondCost+gcCost) ≤ ceiling.heap)
    (atoms : after.finish ≤ ceiling.atoms) :
    middle.finish ≤ ceiling.atoms ∧ SourceNodeResources ceiling st1 middle ∧
      SourceNodeResources ceiling st2 after ∧ SourceNodeResources ceiling (AssemblyLisp.collect st2 heap next) after := by
  have budgets := original_application_source_budgets head tail gc budget
  obtain ⟨added,records,frontier⟩ := named_apply_cost_extension tail
  have middleAtoms : middle.finish ≤ ceiling.atoms := by omega
  have firstResources := original_evlis_node_resources head budgets.1 middleAtoms
  have secondResources := original_apply_node_resources tail budgets.2.1 atoms
  exact ⟨middleAtoms,firstResources.2,secondResources.2,⟨budgets.2.2.2.2,atoms⟩⟩


end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.original_application_source_budgets
#print axioms SectorLisp.WasmBridge.original_eval_node_resources
#print axioms SectorLisp.WasmBridge.original_evlis_node_resources
#print axioms SectorLisp.WasmBridge.original_evcon_node_resources
#print axioms SectorLisp.WasmBridge.original_apply_node_resources
#print axioms SectorLisp.WasmBridge.original_evlis_cons_source_resources
#print axioms SectorLisp.WasmBridge.original_evcon_selected_source_resources
#print axioms SectorLisp.WasmBridge.original_evcon_skipped_source_resources
#print axioms SectorLisp.WasmBridge.original_anonymous_apply_source_resources
#print axioms SectorLisp.WasmBridge.original_application_child_source_resources
#print axioms SectorLisp.WasmBridge.original_application_core_source_budgets
