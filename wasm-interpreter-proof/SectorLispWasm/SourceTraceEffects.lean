import SectorLispWasm.EvaluationEffects
import SectorLispWasm.ReadCostProperties

namespace SectorLisp.WasmBridge
open Wasm

def biosRequest : X86.BiosEvent → Option X86.TeletypeRequest
  | .keyboard _ => none
  | .teletype request => some request

/-- The source event list contains exactly a consumed input prefix and appended output
requests. No machine execution, successful child, or host post-state occurs in this relation. -/
structure SourceWorldEffects (before after : X86.BiosWorld) (trace : List X86.BiosEvent) : Prop where
  keys : trace.filterMap biosInput++after.keys=before.keys
  teletype : after.teletype=before.teletype++trace.filterMap biosRequest

def SourceTraceEffects (st out : AssemblyLisp.EvalState) (trace : List X86.BiosEvent) : Prop :=
  SourceWorldEffects st.world out.world trace

theorem SourceWorldEffects.refl (w : X86.BiosWorld) : SourceWorldEffects w w [] := by constructor <;> simp

theorem SourceWorldEffects.trans {before middle after : X86.BiosWorld} {a c : List X86.BiosEvent}
    (first : SourceWorldEffects before middle a) (second : SourceWorldEffects middle after c) :
    SourceWorldEffects before after (a++c) := by
  refine ⟨?_,?_⟩
  · rw [List.filterMap_append,List.append_assoc,second.keys,first.keys]
  · rw [second.teletype,first.teletype,List.filterMap_append,List.append_assoc]

/-- Source READ requests retain complete character/page/color data, not only output bytes. -/
theorem reader_events_requests (keys : List X86.BiosKey) :
    (keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).filterMap biosRequest=
      keys.flatMap (AssemblyReader.keyRequests browserReaderContext) := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    simp [List.flatMap_cons,AssemblyReader.keyEvents,List.filterMap_cons,List.filterMap_append,
      List.filterMap_map,Function.comp_def,biosRequest,ih]

theorem source_trace_of_reader_effects {st out : AssemblyReader.ReaderState} {events : List X86.BiosEvent}
    {consumed : Nat} (source : ReadSourceEffects browserReaderContext st out events consumed) :
    SourceTraceEffects st.eval out.eval events := by
  refine ⟨?_,?_⟩
  · rw [source.events,reader_events_input,source.keys,List.take_append_drop]
  · rw [source.events,reader_events_requests]; exact source.teletype

/-- Every original finite Read derivation supplies exact source prefix/output effects. -/
theorem read_source_trace {st out : AssemblyReader.ReaderState} {result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read browserReaderContext st out result events) :
    SourceTraceEffects st.eval out.eval events := by
  obtain ⟨cost,consumed,budget,effects,bound,positive⟩:=read_source_observations _ source
  exact source_trace_of_reader_effects effects

/-- The original PRINT primitive's finite source derivation changes only its requested output. -/
theorem print_source_trace {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st out : AssemblyLisp.EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyPrinter.PrintBuiltin context names st arguments first environment out result events) :
    SourceTraceEffects st out events := by
  obtain ⟨registers,requests,printed,resultEq,represented,outEq,eventEq⟩:=source
  subst out; subst events
  have empty : requests.filterMap (fun _ => (none : Option X86.BiosKey))=[] := by
    clear printed
    induction requests with
    | nil => rfl
    | cons r rs ih => simp only [List.filterMap_cons,ih]
  constructor
  · simp [List.filterMap_map,Function.comp_def,biosInput,empty,AssemblyPrinter.printedState]
  · simp [List.filterMap_map,Function.comp_def,biosRequest,AssemblyPrinter.printedState]

/-- The original evaluator leaves primitive effects abstract. Its source observation
contract must be supplied by finite READ/PRINT specifications, never machine-run oracles. -/
structure PrimitiveSourceEffects (effects : AssemblyLisp.PrimitiveEffects) : Prop where
  read : ∀ {st out arguments first environment result events},
    effects.read st arguments first environment out result events → SourceTraceEffects st out events
  print : ∀ {st out arguments first environment result events},
    effects.print st arguments first environment out result events → SourceTraceEffects st out events

/-- Shared source mutual induction covers ALL original Eval/Evlis/Evcon/Apply branches.
Only the two abstract primitive source interfaces require their stated observation contract.
No evaluator child effect or execution is a premise. -/
theorem eval_source_trace {effects : AssemblyLisp.PrimitiveEffects} (primitive : PrimitiveSourceEffects effects)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Eval effects st expression environment out result events) : SourceTraceEffects st out events := by
  refine AssemblyLisp.Eval.rec
    (motive_1:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_2:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_3:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_4:=fun st _ _ _ out _ events _=>SourceTraceEffects st out events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals intros
  all_goals solve
    | assumption
    | exact SourceWorldEffects.refl _
    | apply SourceWorldEffects.trans <;> assumption
    | apply primitive.read <;> assumption
    | apply primitive.print <;> assumption

/-- Shared source mutual induction covers ALL original Eval/Evlis/Evcon/Apply branches.
Only the two abstract primitive source interfaces require their stated observation contract.
No evaluator child effect or execution is a premise. -/
theorem evlis_source_trace {effects : AssemblyLisp.PrimitiveEffects} (primitive : PrimitiveSourceEffects effects)
    {st out : AssemblyLisp.EvalState} {expressions environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evlis effects st expressions environment out result events) : SourceTraceEffects st out events := by
  refine AssemblyLisp.Evlis.rec
    (motive_1:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_2:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_3:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_4:=fun st _ _ _ out _ events _=>SourceTraceEffects st out events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals intros
  all_goals solve
    | assumption
    | exact SourceWorldEffects.refl _
    | apply SourceWorldEffects.trans <;> assumption
    | apply primitive.read <;> assumption
    | apply primitive.print <;> assumption


/-- Shared source mutual induction covers ALL original Eval/Evlis/Evcon/Apply branches.
Only the two abstract primitive source interfaces require their stated observation contract.
No evaluator child effect or execution is a premise. -/
theorem evcon_source_trace {effects : AssemblyLisp.PrimitiveEffects} (primitive : PrimitiveSourceEffects effects)
    {st out : AssemblyLisp.EvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Evcon effects st clauses environment out result events) : SourceTraceEffects st out events := by
  refine AssemblyLisp.Evcon.rec
    (motive_1:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_2:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_3:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_4:=fun st _ _ _ out _ events _=>SourceTraceEffects st out events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals intros
  all_goals solve
    | assumption
    | exact SourceWorldEffects.refl _
    | apply SourceWorldEffects.trans <;> assumption
    | apply primitive.read <;> assumption
    | apply primitive.print <;> assumption


/-- Shared source mutual induction covers ALL original Eval/Evlis/Evcon/Apply branches.
Only the two abstract primitive source interfaces require their stated observation contract.
No evaluator child effect or execution is a premise. -/
theorem apply_source_trace {effects : AssemblyLisp.PrimitiveEffects} (primitive : PrimitiveSourceEffects effects)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyLisp.Apply effects st function arguments environment out result events) : SourceTraceEffects st out events := by
  refine AssemblyLisp.Apply.rec
    (motive_1:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_2:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_3:=fun st _ _ out _ events _=>SourceTraceEffects st out events)
    (motive_4:=fun st _ _ _ out _ events _=>SourceTraceEffects st out events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals intros
  all_goals solve
    | assumption
    | exact SourceWorldEffects.refl _
    | apply SourceWorldEffects.trans <;> assumption
    | apply primitive.read <;> assumption
    | apply primitive.print <;> assumption


/-- Source mutual induction and actual prefix effects derive the next browser input queue.
No post-evaluation input compatibility is assumed. -/
theorem evaluation_remaining_input {st out : AssemblyLisp.EvalState} {events : List X86.BiosEvent}
    {w v : HostWorld} (source : SourceTraceEffects st out events)
    (actual : EvaluationEffects w v events) (input : ScanInput w st.world.keys) :
    ScanInput v out.world.keys :=
  actual.remainingInput input source.keys.symm

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.SourceWorldEffects.refl
#print axioms SectorLisp.WasmBridge.SourceWorldEffects.trans
#print axioms SectorLisp.WasmBridge.reader_events_requests
#print axioms SectorLisp.WasmBridge.source_trace_of_reader_effects
#print axioms SectorLisp.WasmBridge.read_source_trace
#print axioms SectorLisp.WasmBridge.print_source_trace
#print axioms SectorLisp.WasmBridge.eval_source_trace

#print axioms SectorLisp.WasmBridge.evlis_source_trace
#print axioms SectorLisp.WasmBridge.evcon_source_trace
#print axioms SectorLisp.WasmBridge.apply_source_trace
#print axioms SectorLisp.WasmBridge.evaluation_remaining_input
