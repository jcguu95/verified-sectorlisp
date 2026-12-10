import SectorLisp.AssemblyRead
import SectorLisp.AssemblyWorldInvariant

namespace SectorLisp.AssemblyReader

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Replaying request bytes appends them in order and does not consume keys.
This describes the external BIOS world, without claiming displayed glyphs. -/
theorem teletype_requests_observed (world : BiosWorld)
    (requests : List TeletypeRequest) :
    observeBiosEvents world (requests.map BiosEvent.teletype) =
      some {world with teletype := world.teletype ++ requests} := by
  induction requests generalizing world with
  | nil => simp [observeBiosEvents]
  | cons request rest ih =>
    simpa [observeBiosEvents,observeBiosEvent,List.append_assoc] using
      ih {world with teletype := world.teletype ++ [request]}

/-- The key must be the next available processed key. Its event precedes
all echo requests, including the CR then LF pair when ASCII is thirteen. -/
theorem key_events_observed {context : ReaderContext} {world : BiosWorld}
    {key : BiosKey} {remaining : List BiosKey}
    (available : world.keys = key :: remaining) :
    observeBiosEvents world (keyEvents context key) =
      some {world with
        keys := remaining
        teletype := world.teletype ++ keyRequests context key} := by
  simpa [keyEvents,observeBiosEvents,observeBiosEvent,available] using
    teletype_requests_observed {world with keys := remaining} (keyRequests context key)

/-- A finite prefix is consumed exactly once; the untouched suffix and the
old request log are retained. No key is supplied by an exhausted queue. -/
theorem key_prefix_observed (context : ReaderContext) (keys remaining : List BiosKey)
    (output : List TeletypeRequest) :
    observeBiosEvents ⟨keys ++ remaining,output⟩ (keys.flatMap (keyEvents context)) =
      some ⟨remaining,output ++ keys.flatMap (keyRequests context)⟩ := by
  induction keys generalizing output with
  | nil => simp [observeBiosEvents]
  | cons key rest ih =>
    have first : observeBiosEvents ⟨(key :: rest) ++ remaining,output⟩
        (keyEvents context key) =
        some ⟨rest ++ remaining,output ++ keyRequests context key⟩ :=
      key_events_observed rfl
    have second := ih (output ++ keyRequests context key)
    simpa [List.flatMap_cons,List.append_assoc] using
      AssemblyLisp.observed_bios_events_append first second

/-- Scanner success fixes a positive consumed prefix and its true suffix.
Replaying precisely that prefix's key/echo events produces scanState.world. -/
theorem scan_state_observed {context : ReaderContext} {st : ReaderState}
    {result : TokenScanResult}
    (observed : scanToken st.pending [] st.eval.world.keys = some result) :
    observeBiosEvents st.eval.world (scanEvents context st result) =
      some (scanState context st result).eval.world := by
  have consumed := scan_token_consumed observed
  have prefixRun := key_prefix_observed context
    (st.eval.world.keys.take result.consumed)
    (st.eval.world.keys.drop result.consumed) st.eval.world.teletype
  simpa [List.take_append_drop,scanEvents,scanState,scanRequests,consumed.2.2] using prefixRun

macro "reader_world_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH
    exact AssemblyLisp.observed_bios_events_append (scan_state_observed observed) objectIH
  next =>
    intro st token different nonempty
    rfl
  next =>
    intro st out value events listRun listIH
    exact listIH
  next =>
    intro st result observed closing
    exact scan_state_observed observed
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH
    exact AssemblyLisp.observed_bios_events_append
      (AssemblyLisp.observed_bios_events_append (scan_state_observed observed) headIH) tailIH
))

/-- Every finite semantic READ derivation has an exact deterministic external
world. This law is proved from the reader rules, not supplied as a premise. -/
theorem read_world_observed {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List BiosEvent}
    (run : Read context st out value events) :
    observeBiosEvents st.eval.world events = some out.eval.world := by
  refine Read.rec
    (motive_1 := fun st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    (motive_2 := fun token st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    (motive_3 := fun st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ run
  reader_world_branches

theorem read_object_world_observed {context : ReaderContext} {token : List Byte}
    {st out : ReaderState} {value : Ptr} {events : List BiosEvent}
    (run : ReadObject context token st out value events) :
    observeBiosEvents st.eval.world events = some out.eval.world := by
  refine ReadObject.rec
    (motive_1 := fun st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    (motive_2 := fun token st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    (motive_3 := fun st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ run
  reader_world_branches

theorem read_list_world_observed {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List BiosEvent}
    (run : ReadList context st out value events) :
    observeBiosEvents st.eval.world events = some out.eval.world := by
  refine ReadList.rec
    (motive_1 := fun st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    (motive_2 := fun token st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    (motive_3 := fun st out value events _ =>
      observeBiosEvents st.eval.world events = some out.eval.world)
    ?_ ?_ ?_ ?_ ?_ run
  reader_world_branches

/-- Once an actual machine trace is proved to have the reader's events,
its complete final BIOS world is forced. The event-alignment obligation is
explicit here; this lemma does not claim the missing machine refinement. -/
theorem read_machine_world_agreement {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List BiosEvent} {count : Nat}
    {before after : X86.State} {world : BiosWorld}
    (semantic : Read context st out value events)
    (machine : BiosExecution count before after st.eval.world world events) :
    world = out.eval.world := by
  exact Option.some.inj ((bios_execution_observed machine).symm.trans
    (read_world_observed semantic))

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.teletype_requests_observed
#print axioms SectorLisp.AssemblyReader.key_events_observed
#print axioms SectorLisp.AssemblyReader.key_prefix_observed
#print axioms SectorLisp.AssemblyReader.scan_state_observed
#print axioms SectorLisp.AssemblyReader.read_world_observed
#print axioms SectorLisp.AssemblyReader.read_object_world_observed
#print axioms SectorLisp.AssemblyReader.read_list_world_observed
#print axioms SectorLisp.AssemblyReader.read_machine_world_agreement
