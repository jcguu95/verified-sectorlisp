import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedNamedPrimitiveSource

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Uniform common contract with FIXED before/after SOURCE name boundaries. Child
hypotheses in the forthcoming mutual simulation must use this same contract;
no claim of all-node simulation or initialized metadata completeness is made here. -/
def NamedEvaluationSimulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyLisp.EvalState) (before after : SourceNames) (result : Ptr)
    (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (code : Frame → List AdministrativeInstruction) : Prop :=
  ∀ (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
    EvaluationInputs env bounds st events cost ceiling fuel before.finish steps pending hits s caller m w dynamic →
    NamedEvaluationState env bounds st before fuel steps pending hits s m dynamic →
    NamedEvaluationResult env bounds b out after result events cost ceiling (code caller) fuel steps s caller m w

/-- Complete actual ATOM primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem named_uniform_apply_atom (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    : NamedEvaluationSimulation env bounds b st st boundary boundary (AssemblyLisp.atomResult first) [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_atom_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 13,pending,hits,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    atom_result_encoded first,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual EQ primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem named_uniform_apply_eq (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    : NamedEvaluationSimulation env bounds b st st boundary boundary (AssemblyLisp.eqResult first second) [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_eq_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest second tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found secondFound
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 11,pending,hits,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    eq_result_encoded first second,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CAR primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem named_uniform_apply_car (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : NamedEvaluationSimulation env bounds b st st boundary boundary head [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_car_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest head tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found field
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 14,pending,hits,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded field).2.1,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CDR primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem named_uniform_apply_cdr (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : NamedEvaluationSimulation env bounds b st st boundary boundary tail [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_cdr_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest head tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found field
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 15,pending,hits,dynamic,run,⟨state,named.records⟩,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded field).2.2,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CONS under the SAME full contract: argument field calls,
allocation, ordered names/pages/protected atom map, exact two ticks and caller.
The SOURCE final allocation ceiling is explicit; no machine successor is assumed. -/
theorem named_uniform_apply_cons (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    (capacity : (AssemblyLisp.alloc st first second).data.next≤ceiling.heap) :
    NamedEvaluationSimulation env bounds b st (AssemblyLisp.alloc st first second) boundary boundary (.cell st.data.next) [] 2 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs named
  have enough : 2≤fuel := by have budget:=inputs.enough; omega
  have room : st.data.next<env.heapLimit := by
    have limit:=inputs.heapSpace
    change st.data.next+1≤ceiling.heap at capacity
    omega
  obtain ⟨actions,s',run,post,memory,names,pages,growth,encoded,effects⟩:=apply_cons_correct env bounds b st
    fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat) pending hits s m caller w dynamic symbol
    arguments environment first rest second tail inputs.state.runtime inputs.state.memory inputs.state.names
    inputs.state.pages enough room inputs.limits.heapLayout inputs.instanceEq kind found secondFound
  have state : EvaluationState env bounds (AssemblyLisp.alloc st first second) (fuel-2) boundary.finish (steps+2)
      pending hits s' (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next first second) dynamic :=
    ⟨post,memory,names,pages,inputs.state.protectedAtoms⟩
  exact ⟨actions,s',_,hitWorld w 12,pending,hits,dynamic,run,⟨state,named.records⟩,capacity,inputs.atomBound,encoded,growth,
    effects,effects.remainingInput inputs.input (by rfl)⟩

/-- ALL SEVEN named SOURCE primitive branches discharge the SAME full named
uniform contract. Original interval dispatch is retained; no primitive/callee IH.
SOURCE final capacity and PRINT window/bindings remain explicit; recursive resolve
is a separate child duty, excluded here exactly by its original dispatch kind. -/
theorem named_uniform_primitive (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : EvaluatorPrintBindings env printer)
    {metadata : PrimitiveSourceMetadata} {st out : AssemblyLisp.EvalState} {before after : SourceNames}
    {symbol : Nat} {arguments environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : NamedApplyCost metadata st (.atom symbol) arguments environment out result events cost before after)
    (ceiling : EvaluationCeiling) (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (capacity : out.data.next≤ceiling.heap) (atomCapacity : after.finish≤ceiling.atoms)
    (window : st.data.next≤8192) :
    NamedEvaluationSimulation env bounds b st out before after result events cost ceiling
      (applyCall (.atom symbol) arguments environment) := by
  cases source with
  | resolve kind lookup child => exact False.elim (notResolve kind)
  | eq kind found secondFound => exact named_uniform_apply_eq env bounds b before st symbol _ _ _ _ _ _ ceiling kind found secondFound
  | cons kind found secondFound => exact named_uniform_apply_cons env bounds b before st symbol _ _ _ _ _ _ ceiling kind found secondFound capacity
  | atom kind found => exact named_uniform_apply_atom env bounds b before st symbol _ _ _ _ ceiling kind found
  | car kind found field => exact named_uniform_apply_car env bounds b before st symbol _ _ _ _ _ _ ceiling kind found field
  | cdr kind found field => exact named_uniform_apply_cdr env bounds b before st symbol _ _ _ _ _ _ ceiling kind found field
  | read kind found read =>
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_read_simulation env bounds b read kind found ceiling fuel steps pending hits s m caller w dynamic
      (by simpa only [Nat.add_comm] using inputs) named capacity atomCapacity
  | print kind found print =>
    intro fuel steps pending hits s m caller w dynamic inputs named
    simpa only [Nat.add_comm] using named_source_print_simulation env bounds b printer bindings print kind found ceiling fuel steps pending hits s m caller w dynamic
      (by simpa only [Nat.add_comm] using inputs) named window

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.named_uniform_apply_atom
#print axioms SectorLisp.WasmBridge.RepairedReader.named_uniform_apply_eq
#print axioms SectorLisp.WasmBridge.RepairedReader.named_uniform_apply_car
#print axioms SectorLisp.WasmBridge.RepairedReader.named_uniform_apply_cdr
#print axioms SectorLisp.WasmBridge.RepairedReader.named_uniform_apply_cons
#print axioms SectorLisp.WasmBridge.RepairedReader.named_uniform_primitive
