import SectorLispWasm.RepairedPairedNativeCollector
import SectorLispWasm.RepairedRawUniformPrimitives
import SectorLispWasm.RepairedPartialFieldGcContinuation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Only defined original atomic fields are transported. Their atom-only shape
    and inclusion in current records suffice; no full field-map equality is
    imposed on the original frozen source map. -/
theorem paired_original_atomic_fields {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {left right : AssemblyLisp.EvalState} {names : SourceNames} {sigma : Nat → Nat}
    {fuel : Nat} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (actual : RawRecordEvaluationState env bounds right names fuel steps pending hits s m dynamic) :
    ∀ symbol p q, left.atomicFields symbol=some (p,q) →
      right.atomicFields symbol=some (mapPtr sigma p,mapPtr sigma q) := by
  intro symbol p q found
  obtain ⟨a,b,head,tail⟩:=atoms symbol p q found
  cases head;cases tail
  rw [actual.fields]
  exact included symbol _ _ found

/-- Every selected original fetch transports its exact fields. Heap cells use
    the full bijection; original atomic fields use only their defined partial
    domain and actual raw-record coherence. No atom-field equality is assumed. -/
theorem paired_original_fetch {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {left right : AssemblyLisp.EvalState} {names : SourceNames} {sigma : Nat → Nat}
    {fuel : Nat} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (actual : RawRecordEvaluationState env bounds right names fuel steps pending hits s m dynamic)
    {pointer p q : Ptr} (found : AssemblyLisp.fetch left pointer=some (p,q)) :
    AssemblyLisp.fetch right (mapPtr sigma pointer)=some (mapPtr sigma p,mapPtr sigma q) := by
  cases pointer with
  | atom symbol => exact paired_original_atomic_fields included atoms actual symbol p q found
  | cell address => exact (paired.fields address p q).mp found

/-- ATOM classification and its exact typed truth result commute with pairing. -/
theorem paired_atom_result (sigma : Nat → Nat) (pointer : Ptr) :
    AssemblyLisp.atomResult (mapPtr sigma pointer)=mapPtr sigma (AssemblyLisp.atomResult pointer) := by
  cases pointer <;> rfl

private theorem paired_ptr_injective {sigma : Nat → Nat} (injective : Function.Injective sigma) :
    Function.Injective (mapPtr sigma) := by
  intro p q same
  cases p <;> cases q <;> simp only [mapPtr,Ptr.atom.injEq,Ptr.cell.injEq] at same ⊢
  · exact same
  · cases same
  · cases same
  · exact injective same

/-- EQ preserves exact typed equality and truth values through an injective
    heap map, without equating physical pointer encodings. -/
theorem paired_eq_result {sigma : Nat → Nat} (injective : Function.Injective sigma) (p q : Ptr) :
    AssemblyLisp.eqResult (mapPtr sigma p) (mapPtr sigma q)=mapPtr sigma (AssemblyLisp.eqResult p q) := by
  by_cases same : p=q
  · subst q
    unfold AssemblyLisp.eqResult
    rw [ite_eq_left (Eq.refl _),ite_eq_left (Eq.refl _)]
    rfl
  · have different : mapPtr sigma p≠mapPtr sigma q := fun h=>same (paired_ptr_injective injective h)
    unfold AssemblyLisp.eqResult
    rw [ite_eq_right different,ite_eq_right same]
    rfl

/-- Every finite original symbol lookup constructs actual Eval22 on the paired
    heap with exact cost, mapped result and the full common raw-state contract. -/
theorem raw_paired_symbol (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (left right : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (paired : HeapPairing left.data right.data sigma) (symbol : Nat) (environment result : Ptr)
    (cost : Nat) (ceiling : EvaluationCeiling) (different : symbol≠0)
    (source : AssocCost left.data.heap (.atom symbol) environment result cost)
    (encoded : Encodable (.atom symbol)) :
    RawRecordEvaluationSimulation env bounds b right right names names (mapPtr sigma result) [] (1+cost) ceiling
      (RepairedReader.evaluationCall 22 (.atom symbol) (mapPtr sigma environment)) := by
  have lookup:=heap_pairing_assoc paired source
  exact raw_uniform_symbol env bounds b names right symbol (mapPtr sigma environment) (mapPtr sigma result)
    cost ceiling different (by simpa only [mapPtr] using lookup) encoded

/-- Original QUOTE uses both transported fetches, including original partial
    atomic argument fields. Actual Eval22 returns the mapped value and full
    raw-state/resource/observation contract; no callee or future state is given. -/
theorem raw_paired_quote (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (left right : AssemblyLisp.EvalState)
    (sigma : Nat → Nat) (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (address : Nat) (environment arguments value tail : Ptr) (ceiling : EvaluationCeiling)
    (found : AssemblyLisp.fetch left (.cell address)=some (.atom 12,arguments))
    (valueFound : AssemblyLisp.fetch left arguments=some (value,tail)) :
    RawRecordEvaluationSimulation env bounds b right right names names (mapPtr sigma value) [] 1 ceiling
      (RepairedReader.evaluationCall 22 (.cell (sigma address)) (mapPtr sigma environment)) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have first:=paired_original_fetch paired included atoms inputs.state found
  have second:=paired_original_fetch paired included atoms inputs.state valueFound
  exact raw_uniform_quote env bounds b names effects right (sigma address) (mapPtr sigma environment)
    (mapPtr sigma arguments) (mapPtr sigma value) (mapPtr sigma tail) ceiling first second
    fuel steps pending hits s m caller w dynamic inputs

/-- Complete paired ATOM preserves original dispatch/fetches, actual caller
    execution and full raw state/cost/observations. Original partial atomic
    fields are transported from inclusion and atom-only shape, not equated
    with every raw field. No successor-state or callee-run premise is assumed. -/
theorem raw_paired_apply_atom (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (left right : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (symbol : Nat) (arguments environment first rest : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch left arguments=some (first,rest)) :
    RawRecordEvaluationSimulation env bounds b right right names names (mapPtr sigma (AssemblyLisp.atomResult first)) [] 1 ceiling
      (RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have firstFound:=paired_original_fetch paired included atoms inputs.state found
  rw [←paired_atom_result sigma first]
  exact raw_uniform_apply_atom env bounds b names right symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest) ceiling kind firstFound
    fuel steps pending hits s m caller w dynamic inputs

/-- Complete paired EQ preserves original dispatch/fetches, actual caller
    execution and full raw state/cost/observations. Original partial atomic
    fields are transported from inclusion and atom-only shape, not equated
    with every raw field. No successor-state or callee-run premise is assumed. -/
theorem raw_paired_apply_eq (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (left right : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (symbol : Nat) (arguments environment first rest : Ptr) (second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch left arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch left rest=some (second,tail)) :
    RawRecordEvaluationSimulation env bounds b right right names names (mapPtr sigma (AssemblyLisp.eqResult first second)) [] 1 ceiling
      (RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have firstFound:=paired_original_fetch paired included atoms inputs.state found
  have nextFound:=paired_original_fetch paired included atoms inputs.state secondFound
  rw [←paired_eq_result paired.bijective.1 first second]
  exact raw_uniform_apply_eq env bounds b names right symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest) (mapPtr sigma second) (mapPtr sigma tail) ceiling kind firstFound nextFound
    fuel steps pending hits s m caller w dynamic inputs

/-- Complete paired CAR preserves original dispatch/fetches, actual caller
    execution and full raw state/cost/observations. Original partial atomic
    fields are transported from inclusion and atom-only shape, not equated
    with every raw field. No successor-state or callee-run premise is assumed. -/
theorem raw_paired_apply_car (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (left right : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (symbol : Nat) (arguments environment first rest : Ptr) (head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch left arguments=some (first,rest))
    (field : AssemblyLisp.fetch left first=some (head,tail)) :
    RawRecordEvaluationSimulation env bounds b right right names names (mapPtr sigma (head)) [] 1 ceiling
      (RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have firstFound:=paired_original_fetch paired included atoms inputs.state found
  have nextFound:=paired_original_fetch paired included atoms inputs.state field
  exact raw_uniform_apply_car env bounds b names right symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest) (mapPtr sigma head) (mapPtr sigma tail) ceiling kind firstFound nextFound
    fuel steps pending hits s m caller w dynamic inputs

/-- Complete paired CDR preserves original dispatch/fetches, actual caller
    execution and full raw state/cost/observations. Original partial atomic
    fields are transported from inclusion and atom-only shape, not equated
    with every raw field. No successor-state or callee-run premise is assumed. -/
theorem raw_paired_apply_cdr (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (left right : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (symbol : Nat) (arguments environment first rest : Ptr) (head tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch left arguments=some (first,rest))
    (field : AssemblyLisp.fetch left first=some (head,tail)) :
    RawRecordEvaluationSimulation env bounds b right right names names (mapPtr sigma (tail)) [] 1 ceiling
      (RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  have firstFound:=paired_original_fetch paired included atoms inputs.state found
  have nextFound:=paired_original_fetch paired included atoms inputs.state field
  exact raw_uniform_apply_cdr env bounds b names right symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest) (mapPtr sigma head) (mapPtr sigma tail) ceiling kind firstFound nextFound
    fuel steps pending hits s m caller w dynamic inputs

/-- Complete paired CONS preserves original dispatch/fetches, actual caller
    execution and full raw state/cost/observations. Original partial atomic
    fields are transported from inclusion and atom-only shape, not equated
    with every raw field. No successor-state or callee-run premise is assumed. -/
theorem raw_paired_apply_cons (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (left right : AssemblyLisp.EvalState) (sigma : Nat → Nat)
    (paired : HeapPairing left.data right.data sigma)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (symbol : Nat) (arguments environment first rest : Ptr) (second tail : Ptr)
    (ceiling : EvaluationCeiling) (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch left arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch left rest=some (second,tail))
    (capacity : (AssemblyLisp.alloc left first second).data.next≤ceiling.heap) :
    HeapPairing (AssemblyLisp.alloc left first second).data (AssemblyLisp.alloc right (mapPtr sigma first) (mapPtr sigma second)).data sigma ∧
    RawRecordEvaluationSimulation env bounds b right (AssemblyLisp.alloc right (mapPtr sigma first) (mapPtr sigma second)) names names (mapPtr sigma (.cell left.data.next)) [] 2 ceiling
      (RepairedReader.applyCall (.atom symbol) (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  refine ⟨heap_pairing_alloc paired first second,?_⟩
  intro fuel steps pending hits s m caller w dynamic inputs
  have firstFound:=paired_original_fetch paired included atoms inputs.state found
  have nextFound:=paired_original_fetch paired included atoms inputs.state secondFound
  have root : mapPtr sigma (.cell left.data.next)=.cell right.data.next := by
    rw [mapPtr,paired.future left.data.next (Nat.le_refl _),paired.nextEq]
  rw [root]
  have targetCapacity : (AssemblyLisp.alloc right (mapPtr sigma first) (mapPtr sigma second)).data.next≤ceiling.heap := by
    change left.data.next+1≤ceiling.heap at capacity
    change right.data.next+1≤ceiling.heap
    rwa [←paired.nextEq]
  exact raw_uniform_apply_cons env bounds b names right symbol (mapPtr sigma arguments) (mapPtr sigma environment) (mapPtr sigma first) (mapPtr sigma rest) (mapPtr sigma second) (mapPtr sigma tail) ceiling kind firstFound nextFound targetCapacity
    fuel steps pending hits s m caller w dynamic inputs

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_original_atomic_fields
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_original_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_atom_result
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_eq_result
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_symbol
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_quote
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_atom
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_eq
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_car
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_cdr
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_cons
