import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvaluationSimulation
import SectorLispWasm.RepairedApplyAtomCorrect
import SectorLispWasm.RepairedApplyEqCorrect
import SectorLispWasm.RepairedApplyConsCorrect

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual tick changes no common memory, ordered names, pages or protected atoms. -/
theorem EvaluationState.afterTick {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {fuel finish : Nat} {steps pending hits : I32}
    {s : StoreRecord} {m : Memory} {dynamic : List (Nat × List X86.Byte)}
    (state : EvaluationState env bounds st fuel finish steps pending hits s m dynamic) (positive : 0<fuel) :
    EvaluationState env bounds st (fuel-1) finish (steps+1) pending hits
      (scanTickStore env.toScanRuntime s fuel steps) m dynamic :=
  ⟨state.runtime.afterTick positive,state.memory,state.names,state.pages,state.protectedAtoms⟩

theorem atom_result_encoded (p : Ptr) : Encodable (AssemblyLisp.atomResult p) := by
  cases p <;> change _<32768 <;> decide

theorem eq_result_encoded (p q : Ptr) : Encodable (AssemblyLisp.eqResult p q) := by
  unfold AssemblyLisp.eqResult
  split <;> change _<32768 <;> decide

/-- Complete actual ATOM primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem evaluation_apply_atom (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    : EvaluationSimulation env bounds b st st (AssemblyLisp.atomResult first) [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_atom_correct env st fuel finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 13,finish,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    atom_result_encoded first,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual EQ primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem evaluation_apply_eq (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    : EvaluationSimulation env bounds b st st (AssemblyLisp.eqResult first second) [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_eq_correct env st fuel finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest second tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found secondFound
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 11,finish,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    eq_result_encoded first second,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CAR primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem evaluation_apply_car (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : EvaluationSimulation env bounds b st st head [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_car_correct env st fuel finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest head tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found field
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 14,finish,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded field).2.1,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CDR primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem evaluation_apply_cdr (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : EvaluationSimulation env bounds b st st tail [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_cdr_correct env st fuel finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest head tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found field
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 15,finish,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded field).2.2,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CONS under the SAME full contract: argument field calls,
allocation, ordered names/pages/protected atom map, exact two ticks and caller.
The SOURCE final allocation ceiling is explicit; no machine successor is assumed. -/
theorem evaluation_apply_cons (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    (capacity : (AssemblyLisp.alloc st first second).data.next≤ceiling.heap) :
    EvaluationSimulation env bounds b st (AssemblyLisp.alloc st first second) (.cell st.data.next) [] 2 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel finish steps pending hits s m caller w dynamic inputs
  have enough : 2≤fuel := by have budget:=inputs.enough; omega
  have room : st.data.next<env.heapLimit := by
    have limit:=inputs.heapSpace
    change st.data.next+1≤ceiling.heap at capacity
    omega
  obtain ⟨actions,s',run,post,memory,names,pages,growth,encoded,effects⟩:=apply_cons_correct env bounds b st
    fuel finish steps (BitVec.ofNat 32 st.cache.toNat) pending hits s m caller w dynamic symbol
    arguments environment first rest second tail inputs.state.runtime inputs.state.memory inputs.state.names
    inputs.state.pages enough room inputs.limits.heapLayout inputs.instanceEq kind found secondFound
  have state : EvaluationState env bounds (AssemblyLisp.alloc st first second) (fuel-2) finish (steps+2)
      pending hits s' (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next first second) dynamic :=
    ⟨post,memory,names,pages,inputs.state.protectedAtoms⟩
  exact ⟨actions,s',_,hitWorld w 12,finish,pending,hits,dynamic,run,state,capacity,inputs.atomBound,encoded,growth,
    effects,effects.remainingInput inputs.input (by rfl)⟩

/-- ALL original non-I/O primitive ApplyCost constructors discharge the SAME
uniform contract, including noncanonical interval tags. This directly consumes the
original source-cost family; no primitive oracle or recursive IH remains. -/
theorem evaluation_silent_primitive (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (effects : AssemblyLisp.PrimitiveEffects) (primitive : PrimitiveCostRelations)
    (st out : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment result : Ptr)
    (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (source : ApplyCost effects primitive st (.atom symbol) arguments environment out result events cost)
    (notResolve : AssemblyLisp.builtinKind symbol≠.resolve)
    (notRead : AssemblyLisp.builtinKind symbol≠.read) (notPrint : AssemblyLisp.builtinKind symbol≠.print)
    (capacity : out.data.next≤ceiling.heap) :
    EvaluationSimulation env bounds b st out result events cost ceiling (applyCall (.atom symbol) arguments environment) := by
  cases source with
  | resolve kind lookup child => exact False.elim (notResolve kind)
  | eq kind found secondFound => exact evaluation_apply_eq env bounds b st symbol _ _ _ _ _ _ ceiling kind found secondFound
  | cons kind found secondFound => exact evaluation_apply_cons env bounds b st symbol _ _ _ _ _ _ ceiling kind found secondFound capacity
  | atom kind found => exact evaluation_apply_atom env bounds b st symbol _ _ _ _ ceiling kind found
  | car kind found field => exact evaluation_apply_car env bounds b st symbol _ _ _ _ _ _ ceiling kind found field
  | cdr kind found field => exact evaluation_apply_cdr env bounds b st symbol _ _ _ _ _ _ ceiling kind found field
  | read kind found read => exact False.elim (notRead kind)
  | print kind found print => exact False.elim (notPrint kind)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationState.afterTick
#print axioms SectorLisp.WasmBridge.RepairedReader.atom_result_encoded
#print axioms SectorLisp.WasmBridge.RepairedReader.eq_result_encoded
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_atom
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_eq
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_car
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_cdr
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_apply_cons

#print axioms SectorLisp.WasmBridge.RepairedReader.evaluation_silent_primitive
