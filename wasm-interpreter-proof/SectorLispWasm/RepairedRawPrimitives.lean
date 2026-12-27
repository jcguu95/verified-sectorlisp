import SectorLispWasm.RepairedRawEvaluationState
import SectorLispWasm.RepairedEvaluationPrimitives

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The actual tick preserves exact agreement with current source name records. -/
theorem RawRecordEvaluationState.afterTick {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel : Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) :
    RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
      (scanTickStore env.toScanRuntime s fuel steps) m dynamic :=
  ⟨state.runtime.afterTick positive,state.memory,state.nameMemory,state.pages,state.records,state.fields⟩

/-- Complete actual Apply19 ATOM preserves the decoder-admitted raw field invariant,
including states established by READ. Field results may be cell-valued;
encodability does not assume allocation of a returned cell. -/
theorem raw_apply_atom_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (arguments environment first rest : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.atom)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))  :
    ∃ actions, BrowserRun b actions ⟨s,caller,applyCall (.atom symbol) arguments environment caller,w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord (AssemblyLisp.atomResult first))],hitWorld w 13⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
        (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (AssemblyLisp.atomResult first) ∧ EvaluationEffects w (hitWorld w 13) [] := by
  obtain ⟨actions,run,post,effects⟩:=apply_atom_correct env st fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w symbol arguments environment first rest
    state.runtime state.memory positive instanceEq kind found
  exact ⟨actions,run,state.afterTick positive,atom_result_encoded first,effects⟩

/-- Complete actual Apply19 EQ preserves the decoder-admitted raw field invariant,
including states established by READ. Field results may be cell-valued;
encodability does not assume allocation of a returned cell. -/
theorem raw_apply_eq_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (arguments environment first rest : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.eq)
    (found : AssemblyLisp.fetch st arguments=some (first,rest)) (second tail : Ptr)
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail)) :
    ∃ actions, BrowserRun b actions ⟨s,caller,applyCall (.atom symbol) arguments environment caller,w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord (AssemblyLisp.eqResult first second))],hitWorld w 11⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
        (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (AssemblyLisp.eqResult first second) ∧ EvaluationEffects w (hitWorld w 11) [] := by
  obtain ⟨actions,run,post,effects⟩:=apply_eq_correct env st fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w symbol arguments environment first rest second tail
    state.runtime state.memory positive instanceEq kind found secondFound
  exact ⟨actions,run,state.afterTick positive,eq_result_encoded first second,effects⟩

/-- Complete actual Apply19 CAR preserves the decoder-admitted raw field invariant,
including states established by READ. Field results may be cell-valued;
encodability does not assume allocation of a returned cell. -/
theorem raw_apply_car_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (arguments environment first rest : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.car)
    (found : AssemblyLisp.fetch st arguments=some (first,rest)) (head tail : Ptr)
    (field : AssemblyLisp.fetch st first=some (head,tail)) :
    ∃ actions, BrowserRun b actions ⟨s,caller,applyCall (.atom symbol) arguments environment caller,w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord (head))],hitWorld w 14⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
        (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (head) ∧ EvaluationEffects w (hitWorld w 14) [] := by
  obtain ⟨actions,run,post,effects⟩:=apply_car_correct env st fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w symbol arguments environment first rest head tail
    state.runtime state.memory positive instanceEq kind found field
  exact ⟨actions,run,state.afterTick positive,(state.memory.fetch_encoded field).2.1,effects⟩

/-- Complete actual Apply19 CDR preserves the decoder-admitted raw field invariant,
including states established by READ. Field results may be cell-valued;
encodability does not assume allocation of a returned cell. -/
theorem raw_apply_cdr_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (arguments environment first rest : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (found : AssemblyLisp.fetch st arguments=some (first,rest)) (head tail : Ptr)
    (field : AssemblyLisp.fetch st first=some (head,tail)) :
    ∃ actions, BrowserRun b actions ⟨s,caller,applyCall (.atom symbol) arguments environment caller,w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,
        [const32 (runtimeWord (tail))],hitWorld w 15⟩ ∧
      RawRecordEvaluationState env bounds st names (fuel-1) (steps+1) pending hits
        (scanTickStore env.toScanRuntime s fuel steps) m dynamic ∧
      Encodable (tail) ∧ EvaluationEffects w (hitWorld w 15) [] := by
  obtain ⟨actions,run,post,effects⟩:=apply_cdr_correct env st fuel names.finish steps
    (BitVec.ofNat 32 st.cache.toNat) pending (BitVec.ofNat 32 bounds.scratch) hits
    s m caller b w symbol arguments environment first rest head tail
    state.runtime state.memory positive instanceEq kind found field
  exact ⟨actions,run,state.afterTick positive,(state.memory.fetch_encoded field).2.2,effects⟩

/-- Complete actual CONS retains raw fields through both ticks and
physical heap allocation. All argument fetches and caller execution are derived. -/
theorem raw_apply_cons_correct (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (names : SourceNames) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (b : HostBindings) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (symbol : Nat) (arguments environment first rest second tail : Ptr)
    (state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (enough : 2≤fuel) (room : st.data.next<env.heapLimit)
    (layout : cellAddress env.heapLimit≤bounds.scratch) (instanceEq : caller.inst=env.inst)
    (kind : AssemblyLisp.builtinKind symbol=.cons)
    (found : AssemblyLisp.fetch st arguments=some (first,rest))
    (secondFound : AssemblyLisp.fetch st rest=some (second,tail)) :
    ∃ actions s', BrowserRun b actions
      ⟨s,caller,applyCall (.atom symbol) arguments environment caller,w⟩
      ⟨s',caller,[const32 (runtimeWord (.cell st.data.next))],hitWorld w 12⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.alloc st first second) names
        (fuel-2) (steps+2) pending hits s'
        (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next first second) dynamic ∧
      lengthMem m≤lengthMem (cellMemory (ensuredMemory m (allocEnd st.data.next)) st.data.next first second) ∧
      Encodable (.cell st.data.next) ∧ EvaluationEffects w (hitWorld w 12) [] := by
  obtain ⟨actions,s',run,post,memory,nameMemory,pages,growth,encoded,effects⟩:=
    apply_cons_correct env bounds b st fuel names.finish steps (BitVec.ofNat 32 st.cache.toNat)
      pending hits s m caller w dynamic symbol arguments environment first rest second tail
      state.runtime state.memory state.nameMemory state.pages enough room layout instanceEq kind found secondFound
  exact ⟨actions,s',run,⟨post,memory,nameMemory,pages,state.records,state.fields⟩,growth,encoded,effects⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterTick
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_atom_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_eq_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_car_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_cdr_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_apply_cons_correct
