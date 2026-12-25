import SectorLispWasm.RepairedRecordUniformBase

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete actual ATOM primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem record_uniform_apply_atom (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    : RecordEvaluationSimulation env bounds b st st boundary boundary (AssemblyLisp.atomResult first) [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_atom_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 13,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    atom_result_encoded first,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual EQ primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem record_uniform_apply_eq (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    : RecordEvaluationSimulation env bounds b st st boundary boundary (AssemblyLisp.eqResult first second) [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_eq_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest second tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found secondFound
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 11,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    eq_result_encoded first second,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CAR primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem record_uniform_apply_car (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : RecordEvaluationSimulation env bounds b st st boundary boundary head [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_car_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest head tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found field
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 14,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded field).2.1,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CDR primitive under the SAME full evaluator contract.
All original dispatch tags/fetches are retained; no callee or successor-state IH. -/
theorem record_uniform_apply_cdr (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : RecordEvaluationSimulation env bounds b st st boundary boundary tail [] 1 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have positive : 0<fuel := by have enough:=inputs.enough; omega
  obtain ⟨actions,run,post,effects⟩:=apply_cdr_correct env st fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w symbol arguments environment first rest head tail
    inputs.state.runtime inputs.state.memory positive inputs.instanceEq kind found field
  have state:=inputs.state.afterTick positive
  exact ⟨actions,_,m,hitWorld w 15,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,
    (inputs.state.memory.fetch_encoded field).2.2,Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual CONS under the SAME full contract: argument field calls,
allocation, ordered names/pages/record-derived atom map, exact two ticks and caller.
The SOURCE final allocation ceiling is explicit; no machine successor is assumed. -/
theorem record_uniform_apply_cons (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (boundary : SourceNames)
    (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    (capacity : (AssemblyLisp.alloc st first second).data.next≤ceiling.heap) :
    RecordEvaluationSimulation env bounds b st (AssemblyLisp.alloc st first second) boundary boundary (.cell st.data.next) [] 2 ceiling
      (applyCall (.atom symbol) arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have enough : 2≤fuel := by have budget:=inputs.enough; omega
  have room : st.data.next<env.heapLimit := by
    have limit:=inputs.heapSpace
    change st.data.next+1≤ceiling.heap at capacity
    omega
  obtain ⟨actions,s',run,post,memory,names,pages,growth,encoded,effects⟩:=apply_cons_correct env bounds b st
    fuel boundary.finish steps (BitVec.ofNat 32 st.cache.toNat) pending hits s m caller w dynamic symbol
    arguments environment first rest second tail inputs.state.runtime inputs.state.memory inputs.state.nameMemory
    inputs.state.pages enough room inputs.limits.heapLayout inputs.instanceEq kind found secondFound
  have state : RecordEvaluationState env bounds (AssemblyLisp.alloc st first second) boundary (fuel-2) (steps+2)
      pending hits s' (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next first second) dynamic :=
    ⟨post,memory,names,pages,inputs.state.records,inputs.state.fields⟩
  exact ⟨actions,s',_,hitWorld w 12,pending,hits,dynamic,run,state,capacity,inputs.atomBound,encoded,growth,
    effects,effects.remainingInput inputs.input (by rfl)⟩


end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_atom
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_eq
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_car
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_cdr
#print axioms SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_cons
