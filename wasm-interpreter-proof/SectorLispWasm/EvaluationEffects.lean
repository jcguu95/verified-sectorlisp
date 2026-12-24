import SectorLispWasm.EvlisComposition
import SectorLispWasm.PrintInvariant
import SectorLispWasm.ReadSourceEffects

namespace SectorLisp.WasmBridge
open Wasm

def biosOutput : X86.BiosEvent → Option I32
  | .keyboard _ => none
  | .teletype request => some (extendedByte request.character)
def biosInput : X86.BiosEvent → Option X86.BiosKey
  | .keyboard key => some key
  | .teletype _ => none

/-- One ordered observation contract for Eval, Evlis, Evcon and Apply. It includes
READ keyboard/echo events and PRINT requests in the SAME source event list. Host rule
bookkeeping is deliberately absent from source BIOS events; input and mutation buffers
remain fixed. The position increment follows from the actual source keyboard events. -/
structure EvaluationEffects (w w' : HostWorld) (trace : List X86.BiosEvent) : Prop where
  output : w'.output=w.output++trace.filterMap biosOutput
  events : w'.events=w.events++trace.map projectedReaderEvent
  keys : w'.keys=w.keys
  position : w'.position=w.position+(trace.filterMap biosInput).length
  mutations : w'.mutations=w.mutations

theorem EvaluationEffects.refl (w : HostWorld) : EvaluationEffects w w [] := by constructor <;> simp

theorem EvaluationEffects.hit (w : HostWorld) (rule : I32) :
    EvaluationEffects w (hitWorld w rule) [] := by constructor <;> simp [hitWorld]

/-- Ordered effects compose without reordering READ and PRINT or merging their events. -/
theorem EvaluationEffects.trans {w v z : HostWorld} {first second : List X86.BiosEvent}
    (left : EvaluationEffects w v first) (right : EvaluationEffects v z second) :
    EvaluationEffects w z (first++second) := by
  refine ⟨?_,?_,right.keys.trans left.keys,?_,right.mutations.trans left.mutations⟩
  · rw [right.output,left.output,List.filterMap_append,List.append_assoc]
  · rw [right.events,left.events,List.map_append,List.append_assoc]
  · rw [right.position,left.position,List.filterMap_append,List.length_append,Nat.add_assoc]

/-- Each source READ key contributes its keyboard event, followed by its exact echo bytes. -/
theorem reader_events_output (keys : List X86.BiosKey) :
    (keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).filterMap biosOutput=
      (keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).map (fun r=>extendedByte r.character) := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    simp [List.flatMap_cons,AssemblyReader.keyEvents,biosOutput,List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,ih]

theorem reader_events_input (keys : List X86.BiosKey) :
    (keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).filterMap biosInput=keys := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    simp [List.flatMap_cons,AssemblyReader.keyEvents,biosInput,List.filterMap_append,List.filterMap_map,Function.comp_def,ih]

/-- Every completed reader observation already supplies the uniform Eval observation contract. -/
theorem EvaluationEffects.ofScan {w v : HostWorld} {keys : List X86.BiosKey}
    (effects : ScanEffects w v keys) :
    EvaluationEffects w v (keys.flatMap (AssemblyReader.keyEvents browserReaderContext)) := by
  refine ⟨?_,effects.events,effects.keys,?_,effects.mutations⟩
  · rw [reader_events_output]; exact effects.output
  · rw [reader_events_input]; exact effects.position

/-- PRINT's existing complete observation theorem supplies the same contract with no keys. -/
theorem EvaluationEffects.ofPrint {w v : HostWorld} {requests : List X86.TeletypeRequest}
    (effects : PrintEffects w v requests) :
    EvaluationEffects w v (requests.map X86.BiosEvent.teletype) := by
  refine ⟨?_,?_,effects.keys,?_,effects.mutations⟩
  · simpa [List.filterMap_map,Function.comp_def,biosOutput] using effects.output
  · simpa [List.map_map,Function.comp_def,projectedReaderEvent] using effects.events
  · have empty : requests.filterMap (fun _ => (none : Option X86.BiosKey))=[] := by
      clear effects
      induction requests with
      | nil => rfl
      | cons r rs ih => simp only [List.filterMap_cons,ih]
    simpa [List.filterMap_map,Function.comp_def,biosInput,empty] using effects.position

/-- Once source keyboard events are an input prefix, the completed effects determine
remaining browser input. No post-child ScanInput premise is assumed. -/
theorem EvaluationEffects.remainingInput {w v : HostWorld} {events : List X86.BiosEvent}
    {keys remaining : List X86.BiosKey} (effects : EvaluationEffects w v events)
    (input : ScanInput w keys) (decomposition : keys=events.filterMap biosInput++remaining) :
    ScanInput v remaining := by
  unfold ScanInput
  rw [effects.keys,effects.position,←List.drop_drop,input,decomposition,←List.map_drop,List.drop_left]

/-- The source reader and its actual host observations derive BOTH the common Eval effects
and final queue compatibility; the complete reader theorem need not assume either postcondition. -/
theorem evaluation_reader_effects {st out : AssemblyReader.ReaderState} {events : List X86.BiosEvent}
    {consumed : Nat} {w v : HostWorld}
    (source : ReadSourceEffects browserReaderContext st out events consumed)
    (actual : ScanEffects w v (st.eval.world.keys.take consumed)) (input : ScanInput w st.eval.world.keys) :
    EvaluationEffects w v events ∧ ScanInput v out.eval.world.keys := by
  refine ⟨?_,?_⟩
  · rw [source.events]; exact EvaluationEffects.ofScan actual
  · rw [source.keys]; exact input.afterEffects actual source.bound

/-- Output and event capacities for the next child follow from exact prefix effects. -/
theorem EvaluationEffects.output_length {w v : HostWorld} {trace : List X86.BiosEvent}
    (effects : EvaluationEffects w v trace) : v.output.length=w.output.length+(trace.filterMap biosOutput).length := by
  rw [effects.output,List.length_append]

theorem EvaluationEffects.event_length {w v : HostWorld} {trace : List X86.BiosEvent}
    (effects : EvaluationEffects w v trace) : v.events.length=w.events.length+trace.length := by
  rw [effects.events,List.length_append,List.length_map]

theorem EvaluationEffects.remainingRoom {w v : HostWorld} {first second : List X86.BiosEvent}
    (effects : EvaluationEffects w v first)
    (outputRoom : w.output.length+((first++second).filterMap biosOutput).length≤262144)
    (eventRoom : w.events.length+(first++second).length≤524288) :
    v.output.length+(second.filterMap biosOutput).length≤262144 ∧ v.events.length+second.length≤524288 := by
  rw [List.filterMap_append,List.length_append] at outputRoom
  rw [List.length_append] at eventRoom
  rw [effects.output_length,effects.event_length]
  omega

/-- Evlis's entry hit6 and both source child event lists compose into the common effects;
allocation/caller return change neither the host world nor event order. Child effects must
come from the source mutual induction, not an assumed combined final observation. -/
theorem evaluation_evlis_effects {w headWorld tailWorld : HostWorld} {headEvents tailEvents : List X86.BiosEvent}
    (head : EvaluationEffects (hitWorld w 6) headWorld headEvents)
    (tail : EvaluationEffects headWorld tailWorld tailEvents) :
    EvaluationEffects w tailWorld (headEvents++tailEvents) := by
  simpa only [List.nil_append] using ((EvaluationEffects.hit w 6).trans head).trans tail

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.EvaluationEffects.refl
#print axioms SectorLisp.WasmBridge.EvaluationEffects.hit
#print axioms SectorLisp.WasmBridge.EvaluationEffects.trans
#print axioms SectorLisp.WasmBridge.reader_events_output
#print axioms SectorLisp.WasmBridge.reader_events_input
#print axioms SectorLisp.WasmBridge.EvaluationEffects.ofScan
#print axioms SectorLisp.WasmBridge.EvaluationEffects.ofPrint
#print axioms SectorLisp.WasmBridge.EvaluationEffects.remainingInput
#print axioms SectorLisp.WasmBridge.evaluation_reader_effects

#print axioms SectorLisp.WasmBridge.EvaluationEffects.output_length
#print axioms SectorLisp.WasmBridge.EvaluationEffects.event_length
#print axioms SectorLisp.WasmBridge.EvaluationEffects.remainingRoom
#print axioms SectorLisp.WasmBridge.evaluation_evlis_effects
