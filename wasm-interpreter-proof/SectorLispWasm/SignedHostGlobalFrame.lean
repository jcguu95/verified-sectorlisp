import SectorLispWasm.SignedHostMutations
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge.SignedHost
open Wasm SlispCompiler.Wasm

def mutationStore : MutationOutcome → StoreRecord
  | .normal store => store
  | .failed store _ => store

def outcomeStore : HostOutcome → StoreRecord
  | .normal reply => reply.store
  | .failed observation => observation.store

private theorem mutation_globals (b : HostBindings) (s : StoreRecord) (u : HostMutation)
    (result : MutationOutcome) (computed : mutationOutcome b s u=some result) :
    (mutationStore result).globals=s.globals := by
  unfold mutationOutcome at computed
  cases countLookup : s.globals[b.countAddress]? with
  | none => simp [countLookup] at computed
  | some count =>
    cases countValue : count.val <;> simp [countLookup,countValue] at computed
    rename_i n
    by_cases outside : (u.cell : Int)≥n.toInt
    · simp [outside] at computed
      subst result
      rfl
    · simp only [outside,ite_false] at computed
      cases memoryLookup : s.mems[b.memoryAddress]? with
      | none => simp [memoryLookup] at computed
      | some m =>
        simp only [memoryLookup,Option.bind_some] at computed
        by_cases room : (cellAddress u.cell+if u.cdr then 4 else 0)+4≤lengthMem m
        · simp only [room,ite_true,Option.some.injEq] at computed
          subst result
          rfl
        · simp only [room,ite_false,Option.some.injEq] at computed
          subst result
          rfl

/-- Every signed mutation list preserves the entire global list, including
failed outcomes after arbitrary earlier writes. No count/capacity bound or
successful mutation premise is required. -/
theorem mutations_globals (b : HostBindings) (s : StoreRecord) (event : Nat)
    (us : List HostMutation) (result : MutationOutcome)
    (computed : mutationsOutcome b event us s=some result) :
    (mutationStore result).globals=s.globals := by
  induction us generalizing s with
  | nil =>
    simp only [mutationsOutcome,Option.some.injEq] at computed
    subst result
    rfl
  | cons u us ih =>
    by_cases selected : u.event=event
    · cases single : mutationOutcome b s u with
      | none => simp [mutationsOutcome,selected,single] at computed
      | some first =>
        cases first with
        | failed out reason =>
          simp [mutationsOutcome,selected,single] at computed
          subst result
          exact mutation_globals b s u (.failed out reason) single
        | normal next =>
          have globals := mutation_globals b s u (.normal next) single
          have later : mutationsOutcome b event us next=some result := by
            simpa [mutationsOutcome,selected,single] using computed
          exact (ih next later).trans globals
    · apply ih s
      simpa [mutationsOutcome,selected] using computed

/-- Event push, event-limit failure and earlier mutation failure all preserve
the exact globals. This is valid independently of the signed count bound. -/
theorem event_globals (b : HostBindings) (s : StoreRecord) (w : HostWorld)
    (kind a x c : I32) (result : HostOutcome)
    (computed : eventOutcome b s w kind a x c=some result) :
    (outcomeStore result).globals=s.globals := by
  unfold eventOutcome at computed
  cases mutations : mutationsOutcome b w.events.length w.mutations s with
  | none => simp [mutations] at computed
  | some outcome =>
    have globals := mutations_globals b s w.events.length w.mutations outcome mutations
    cases outcome with
    | failed out reason =>
      simp [mutations] at computed
      subst result
      exact globals
    | normal out =>
      by_cases room : w.events.length<524288
      · simp [mutations,room] at computed
        subst result
        exact globals
      · simp [mutations,room] at computed
        subst result
        exact globals

/-- The actual restored constructor store supplies the initial zero count
for every accepted option, including heap_limit=0. All signed event outcomes
match the existing model without an extra count or limit bound premise. -/
theorem initialized_event_outcome_matches (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (w : HostWorld) (kind a x c : I32) (countAddress : b.countAddress=1) :
    eventOutcome b (RepairedReader.BrowserWarmup.restored options) w kind a x c=
      browserOutcome b 2 [.int32 kind,.int32 a,.int32 x,.int32 c]
        (RepairedReader.BrowserWarmup.restored options) w := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  have lookup : (RepairedReader.BrowserWarmup.restored options).globals[b.countAddress]?=
      some {(RepairedReader.BrowserWarmup.runtime options).countTemplate with val := .int32 0} := by
    rw [countAddress]
    exact state.countLookup
  exact event_outcome_matches b (RepairedReader.BrowserWarmup.restored options) w
    {(RepairedReader.BrowserWarmup.runtime options).countTemplate with val := .int32 0}
    0 kind a x c options.heapLimit lookup rfl (by simp) options.heapBound

end SectorLisp.WasmBridge.SignedHost
#print axioms SectorLisp.WasmBridge.SignedHost.mutations_globals
#print axioms SectorLisp.WasmBridge.SignedHost.event_globals
#print axioms SectorLisp.WasmBridge.SignedHost.initialized_event_outcome_matches
