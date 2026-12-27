import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.RepairedRawUniformBase

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- A completed actual run with unchanged address map supplies the full common
paired result. Saved-map continuity is reflexive even when the heaps themselves
have changed through paired allocation. This adapter asserts no child execution. -/
theorem PairedEvaluationResult.same_map {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds} {b : HostBindings}
    {source out actual : AssemblyLisp.EvalState} {sigma : Nat → Nat} {names : SourceNames}
    {result : Ptr} {events : List X86.BiosEvent} {cost : Nat} {ceiling : EvaluationCeiling}
    {code : List AdministrativeInstruction} {fuel : Nat} {steps : I32}
    {s : StoreRecord} {caller : Frame} {m : Memory} {w : HostWorld}
    (paired : PairedEvaluationState out actual sigma names)
    (run : RawRecordEvaluationResult env bounds b actual names (mapPtr sigma result) events cost ceiling
      code fuel steps s caller m w) :
    PairedEvaluationResult env bounds b source out sigma names result events cost ceiling code fuel steps s caller m w :=
  ⟨actual,sigma,paired,fun _ _ => rfl,run⟩

/-- Complete native22 NIL is a genuine base case of the SAME general child
contract. No recursive IH or future state/run is assumed. -/
theorem paired_evaluation_eval_nil (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    PairedEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.atom 0) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (RepairedReader.raw_uniform_eval_nil env bounds b names actual (mapPtr sigma environment) ceiling
      fuel steps pending hits s m caller w dynamic inputs)

/-- Complete native17 NIL supplies the SAME general child contract without an IH. -/
theorem paired_evaluation_evlis_nil (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (environment : Ptr) (ceiling : EvaluationCeiling) :
    PairedEvaluationSimulation env bounds b st st names names (.atom 0) [] 1 ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (.atom 0) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (RepairedReader.raw_uniform_evlis_nil env bounds b names actual (mapPtr sigma environment) ceiling
      fuel steps pending hits s m caller w dynamic inputs)

/-- Every finite original symbol lookup is a base case of the SAME general
contract; actual Assoc/Eval calls and complete postconditions are constructed. -/
theorem paired_evaluation_symbol (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (environment result : Ptr)
    (cost : Nat) (ceiling : EvaluationCeiling) (different : symbol≠0)
    (source : AssocCost st.data.heap (.atom symbol) environment result cost)
    (encoded : Encodable (.atom symbol)) :
    PairedEvaluationSimulation env bounds b st st names names result [] (1+cost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.atom symbol) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (raw_paired_symbol env bounds b names st actual sigma paired.heap symbol environment result cost ceiling
      different source encoded fuel steps pending hits s m caller w dynamic inputs)

/-- Original QUOTE selected fields, including defined original atomic fields,
construct native22 in the SAME general contract with no recursive IH. -/
theorem paired_evaluation_quote (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (address : Nat) (environment arguments value tail : Ptr) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch st (.cell address)=some (.atom 12,arguments))
    (valueFound : AssemblyLisp.fetch st arguments=some (value,tail)) :
    PairedEvaluationSimulation env bounds b st st names names value [] 1 ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (mapPtr sigma (.cell address)) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (raw_paired_quote env bounds b names effects st actual sigma paired.heap paired.included paired.atoms
      address environment arguments value tail ceiling found valueFound fuel steps pending hits s m caller w dynamic inputs)

/-- Complete paired ATOM supplies the SAME general child contract with
no recursive IH, preserving original dispatch/partial fields and full raw results. -/
theorem paired_evaluation_apply_atom (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    : PairedEvaluationSimulation env bounds b st st names names (AssemblyLisp.atomResult first) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (raw_paired_apply_atom env bounds b names st actual sigma paired.heap paired.included paired.atoms
      symbol arguments environment first rest  ceiling kind found 
      fuel steps pending hits s m caller w dynamic inputs)

/-- Complete paired EQ supplies the SAME general child contract with
no recursive IH, preserving original dispatch/partial fields and full raw results. -/
theorem paired_evaluation_apply_eq (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    : PairedEvaluationSimulation env bounds b st st names names (AssemblyLisp.eqResult first second) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (raw_paired_apply_eq env bounds b names st actual sigma paired.heap paired.included paired.atoms
      symbol arguments environment first rest second tail ceiling kind found secondFound
      fuel steps pending hits s m caller w dynamic inputs)

/-- Complete paired CAR supplies the SAME general child contract with
no recursive IH, preserving original dispatch/partial fields and full raw results. -/
theorem paired_evaluation_apply_car (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : PairedEvaluationSimulation env bounds b st st names names (head) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (raw_paired_apply_car env bounds b names st actual sigma paired.heap paired.included paired.atoms
      symbol arguments environment first rest head tail ceiling kind found field
      fuel steps pending hits s m caller w dynamic inputs)

/-- Complete paired CDR supplies the SAME general child contract with
no recursive IH, preserving original dispatch/partial fields and full raw results. -/
theorem paired_evaluation_apply_cdr (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat) (arguments environment first rest : Ptr)
    (head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (field : AssemblyLisp.fetch st first=some (head,tail))
    : PairedEvaluationSimulation env bounds b st st names names (tail) [] 1 ceiling
      (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  exact PairedEvaluationResult.same_map paired
    (raw_paired_apply_cdr env bounds b names st actual sigma paired.heap paired.included paired.atoms
      symbol arguments environment first rest head tail ceiling kind found field
      fuel steps pending hits s m caller w dynamic inputs)

/-- Actual CONS allocation supplies the SAME general child contract and complete
original/actual output pairing. The map stays unchanged and fixes the future root;
original allocation capacity remains explicit. No recursive IH/run is assumed. -/
theorem paired_evaluation_apply_cons (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (st : AssemblyLisp.EvalState) (symbol : Nat)
    (arguments environment first rest second tail : Ptr) (ceiling : EvaluationCeiling)
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail))
    (capacity : (AssemblyLisp.alloc st first second).data.next≤ceiling.heap) :
    PairedEvaluationSimulation env bounds b st (AssemblyLisp.alloc st first second) names names (.cell st.data.next)
      [] 2 ceiling (fun sigma => RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro actual sigma fuel steps pending hits s m caller w dynamic paired inputs
  obtain ⟨allocated,simulation⟩:=raw_paired_apply_cons env bounds b names st actual sigma
    paired.heap paired.included paired.atoms symbol arguments environment first rest second tail ceiling
    kind found secondFound capacity
  have finalPair : PairedEvaluationState (AssemblyLisp.alloc st first second)
      (AssemblyLisp.alloc actual (mapPtr sigma first) (mapPtr sigma second)) sigma names :=
    ⟨allocated,paired.cache,paired.world,paired.included,paired.atoms⟩
  exact PairedEvaluationResult.same_map finalPair
    (simulation fuel steps pending hits s m caller w dynamic inputs)

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationResult.same_map
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_eval_nil
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_nil
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_symbol
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_quote
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_atom
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_eq
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_car
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_cdr
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_cons
