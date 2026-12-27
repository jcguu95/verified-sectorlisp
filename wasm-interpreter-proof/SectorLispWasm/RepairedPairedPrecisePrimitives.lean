import SectorLispWasm.RepairedPairedExactBase
import SectorLispWasm.RepairedRawPrimitives

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Complete original paired ATOM constructs actual Apply19 and all raw state,
heap/map/counter/ordered I/O postconditions with exact source fuel and arbitrary
remaining input. No child IH or future machine run; initial representation and
source fetch duties (plus allocation capacity for CONS) remain explicit. -/
theorem paired_precise_evaluation_apply_atom (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)

    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    : PairedPreciseEvaluationSimulation env bounds b st st names names (AssemblyLisp.atomResult first) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have firstFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  obtain ⟨actions,run,state,encoded,effects⟩:=raw_apply_atom_correct env bounds actual names fuel steps pending hits
    s m caller b w dynamic symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest)
    inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq kind firstFound
  rw [paired_atom_result sigma first] at run encoded
  exact PairedEvaluationResult.same_map paired
    ⟨actions,_,m,hitWorld w 13,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,
      Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete original paired EQ constructs actual Apply19 and all raw state,
heap/map/counter/ordered I/O postconditions with exact source fuel and arbitrary
remaining input. No child IH or future machine run; initial representation and
source fetch duties (plus allocation capacity for CONS) remain explicit. -/
theorem paired_precise_evaluation_apply_eq (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    : PairedPreciseEvaluationSimulation env bounds b st st names names (AssemblyLisp.eqResult first second) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have firstFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have nextFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state secondFound
  obtain ⟨actions,run,state,encoded,effects⟩:=raw_apply_eq_correct env bounds actual names fuel steps pending hits
    s m caller b w dynamic symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest)
    inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq kind firstFound (mapPtr sigma second) (mapPtr sigma tail) nextFound
  rw [paired_eq_result paired.heap.bijective.1 first second] at run encoded
  exact PairedEvaluationResult.same_map paired
    ⟨actions,_,m,hitWorld w 11,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,
      Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete original paired CAR constructs actual Apply19 and all raw state,
heap/map/counter/ordered I/O postconditions with exact source fuel and arbitrary
remaining input. No child IH or future machine run; initial representation and
source fetch duties (plus allocation capacity for CONS) remain explicit. -/
theorem paired_precise_evaluation_apply_car (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : PairedPreciseEvaluationSimulation env bounds b st st names names (head) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have firstFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have nextFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state field
  obtain ⟨actions,run,state,encoded,effects⟩:=raw_apply_car_correct env bounds actual names fuel steps pending hits
    s m caller b w dynamic symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest)
    inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq kind firstFound (mapPtr sigma head) (mapPtr sigma tail) nextFound
  exact PairedEvaluationResult.same_map paired
    ⟨actions,_,m,hitWorld w 14,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,
      Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete original paired CDR constructs actual Apply19 and all raw state,
heap/map/counter/ordered I/O postconditions with exact source fuel and arbitrary
remaining input. No child IH or future machine run; initial representation and
source fetch duties (plus allocation capacity for CONS) remain explicit. -/
theorem paired_precise_evaluation_apply_cdr (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : PairedPreciseEvaluationSimulation env bounds b st st names names (tail) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have firstFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have nextFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state field
  obtain ⟨actions,run,state,encoded,effects⟩:=raw_apply_cdr_correct env bounds actual names fuel steps pending hits
    s m caller b w dynamic symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest)
    inputs.state (by have enough:=inputs.enough;omega) inputs.instanceEq kind firstFound (mapPtr sigma head) (mapPtr sigma tail) nextFound
  exact PairedEvaluationResult.same_map paired
    ⟨actions,_,m,hitWorld w 15,pending,hits,dynamic,run,state,inputs.heapBound,inputs.atomBound,encoded,
      Nat.le_refl _,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete original paired CONS constructs actual Apply19 and all raw state,
heap/map/counter/ordered I/O postconditions with exact source fuel and arbitrary
remaining input. No child IH or future machine run; initial representation and
source fetch duties (plus allocation capacity for CONS) remain explicit. -/
theorem paired_precise_evaluation_apply_cons (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat)
    (arguments environment first rest second tail : Ptr) (ceiling : EvaluationCeiling)
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    (capacity : (AssemblyLisp.alloc st first second).data.next≤ceiling.heap) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.alloc st first second) names names (.cell st.data.next)
      [] 2 ceiling (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  have firstFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state found
  have nextFound:=paired_original_fetch paired.heap paired.included paired.atoms inputs.state secondFound
  have targetCapacity : (AssemblyLisp.alloc actual (mapPtr sigma first) (mapPtr sigma second)).data.next≤ceiling.heap := by
    change st.data.next+1≤ceiling.heap at capacity
    change actual.data.next+1≤ceiling.heap
    rwa [←paired.heap.nextEq]
  have room : actual.data.next<env.heapLimit := by
    change actual.data.next+1≤ceiling.heap at targetCapacity
    have space:=inputs.heapSpace;omega
  obtain ⟨actions,s',run,state,growth,encoded,effects⟩:=raw_apply_cons_correct env bounds actual names fuel steps pending hits
    s m caller b w dynamic symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest)
    (mapPtr sigma second) (mapPtr sigma tail) inputs.state inputs.enough room inputs.limits.heapLayout inputs.instanceEq
    kind firstFound nextFound
  have finalPair : PairedEvaluationState (AssemblyLisp.alloc st first second)
      (AssemblyLisp.alloc actual (mapPtr sigma first) (mapPtr sigma second)) sigma names :=
    ⟨heap_pairing_alloc paired.heap first second,paired.cache,paired.world,paired.included,paired.atoms⟩
  have root : mapPtr sigma (.cell st.data.next)=.cell actual.data.next := by
    rw [mapPtr,paired.heap.future st.data.next (Nat.le_refl _),paired.heap.nextEq]
  rw [←root] at run encoded
  exact PairedEvaluationResult.same_map finalPair
    ⟨actions,s',_,hitWorld w 12,pending,hits,dynamic,run,state,targetCapacity,inputs.atomBound,encoded,
      growth,effects,effects.remainingInput inputs.input (by rfl)⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_atom
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_eq
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_car
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_cdr
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_cons
