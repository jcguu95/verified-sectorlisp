import SectorLispWasm.HostMutationBounds
import SectorLispWasm.HostFaultExecution

namespace SectorLisp.WasmBridge.SignedHost
open Wasm IrisWasm SlispCompiler.Wasm

/-- The wrapper compares a Nat-indexed admitted mutation against the signed
integer exported by the i32 count global. All later operations are unchanged. -/
def mutationOutcome (b : HostBindings) (s : StoreRecord) (u : HostMutation) : Option MutationOutcome := do
  let count ← s.globals[b.countAddress]?
  let .int32 n := count.val | none
  if (u.cell : Int) ≥ n.toInt then some (.failed s .outsideHeap) else do
    let m ← s.mems[b.memoryAddress]?
    let a := cellAddress u.cell + if u.cdr then 4 else 0
    if a+4 ≤ lengthMem m then
      some (.normal (updSMem s (updateListAt s.mems b.memoryAddress (wordMemory m a u.value))))
    else some (.failed s .outsideMemory)

def mutationsOutcome (b : HostBindings) (event : Nat) : List HostMutation → StoreRecord → Option MutationOutcome
  | [], s => some (.normal s)
  | u::us, s => do
      let result ← if u.event=event then mutationOutcome b s u else some (.normal s)
      match result with
      | .normal s' => mutationsOutcome b event us s'
      | .failed s' reason => some (.failed s' reason)

private theorem normal_globals (b : HostBindings) (s next : StoreRecord) (u : HostMutation)
    (normal : hostMutationOutcome b s u=some (.normal next)) : next.globals=s.globals := by
  unfold hostMutationOutcome at normal
  cases countLookup : s.globals[b.countAddress]? with
  | none => simp [countLookup] at normal
  | some count =>
    cases countValue : count.val <;> simp [countLookup,countValue] at normal
    rename_i n
    by_cases outside : u.cell≥n.toNat
    · simp [outside] at normal
    · simp only [outside,ite_false] at normal
      cases memoryLookup : s.mems[b.memoryAddress]? with
      | none => simp [memoryLookup] at normal
      | some m =>
        simp only [memoryLookup,Option.bind_some] at normal
        by_cases room : (cellAddress u.cell+if u.cdr then 4 else 0)+4≤lengthMem m
        · simp only [room,ite_true,Option.some.injEq,MutationOutcome.normal.injEq] at normal
          subst next
          rfl
        · simp [room] at normal

/-- Signed and unsigned mutation guards give identical full outcomes under
the concrete exported count bound. Neither mutation success nor memory room
is a premise; both faults and every actual write are retained. -/
theorem mutation_outcome_matches (b : HostBindings) (s : StoreRecord)
    (count : Global) (n : I32) (limit : Nat) (u : HostMutation)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (countBound : n.toNat≤limit) (accepted : limit≤1000000) :
    mutationOutcome b s u=hostMutationOutcome b s u := by
  have signed := bounded_heap_count_signed_value n limit countBound accepted
  have guard : ((u.cell : Int)≥n.toInt) ↔ u.cell≥n.toNat := by rw [signed];omega
  by_cases outside : u.cell≥n.toNat
  · have signedOutside := guard.mpr outside
    simp [mutationOutcome,hostMutationOutcome,countLookup,countValue,outside,signedOutside]
  · have signedInside : ¬(u.cell : Int)≥n.toInt := by intro bad;exact outside (guard.mp bad)
    simp [mutationOutcome,hostMutationOutcome,countLookup,countValue,outside,signedInside]

/-- Every selected or skipped mutation in an arbitrary ordered list agrees
with the existing host model. Successful writes preserve the exported count,
so the signed guard is justified again at every later selected mutation. -/
theorem mutations_outcome_matches (b : HostBindings) (s : StoreRecord)
    (count : Global) (n : I32) (limit event : Nat) (us : List HostMutation)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (countBound : n.toNat≤limit) (accepted : limit≤1000000) :
    mutationsOutcome b event us s=hostMutationsOutcome b event us s := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    by_cases selected : u.event=event
    · simp only [mutationsOutcome,hostMutationsOutcome,selected,ite_true]
      rw [mutation_outcome_matches b s count n limit u countLookup countValue countBound accepted]
      cases single : hostMutationOutcome b s u with
      | none => rfl
      | some result =>
        cases result with
        | failed out reason => rfl
        | normal next =>
          have globals := normal_globals b s next u single
          have countNext : next.globals[b.countAddress]?=some count := by rw [globals];exact countLookup
          exact ih next countNext
    · simpa [mutationsOutcome,hostMutationsOutcome,selected]
        using ih s countLookup

/-- The signed mutation loop precedes event push and its capacity guard,
matching the wrapper's exact normal and exceptional effect order. -/
def eventOutcome (b : HostBindings) (s : StoreRecord) (w : HostWorld) (kind a x c : I32) :
    Option HostOutcome := do
  let result ← mutationsOutcome b w.events.length w.mutations s
  match result with
  | .failed s' reason => some (.failed ⟨s',w,.mutation reason⟩)
  | .normal s' =>
    let w' := {w with events := w.events++[browserEvent kind a x c]}
    if w.events.length<524288 then some (.normal ⟨s',[],w'⟩)
    else some (.failed ⟨s',w',.eventLimit⟩)

/-- Complete event replies and failures match the existing browser outcome,
including arbitrary prior mutation writes and the just-appended event on
event-limit failure. The actual boundary must still supply its count bound. -/
theorem event_outcome_matches (b : HostBindings) (s : StoreRecord) (w : HostWorld)
    (count : Global) (n kind a x c : I32) (limit : Nat)
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (countBound : n.toNat≤limit) (accepted : limit≤1000000) :
    eventOutcome b s w kind a x c=browserOutcome b 2 [.int32 kind,.int32 a,.int32 x,.int32 c] s w := by
  unfold eventOutcome
  rw [mutations_outcome_matches b s count n limit w.events.length w.mutations countLookup countValue countBound accepted]
  have projection := host_mutations_normal_projection b w.events.length w.mutations s
  cases result : hostMutationsOutcome b w.events.length w.mutations s with
  | none =>
    simp only [result,mutationNormal] at projection
    simp [browserOutcome,browserReply,browserFault,←projection,result]
  | some outcome =>
    cases outcome with
    | failed out reason =>
      simp only [result,mutationNormal] at projection
      simp [browserOutcome,browserReply,browserFault,←projection,result]
    | normal out =>
      simp only [result,mutationNormal] at projection
      by_cases room : w.events.length<524288
      · simp [browserOutcome,browserReply,←projection,room]
      · simp [browserOutcome,browserReply,browserFault,←projection,result,room]

/-- The complete successful event import call is reached by actual Core
steps, and resumes with precisely the signed loop's result and written store. -/
theorem event_call_execution (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (address : Nat) (count : Global) (n kind a x c : I32) (limit : Nat) (reply : HostReply)
    (binding : f.inst.funcs[2]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)))
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (countBound : n.toNat≤limit) (accepted : limit≤1000000)
    (normal : eventOutcome b s w kind a x c=some (.normal reply)) :
    ∃ internal, (∀ action ∈ internal, action=BrowserAction.internal) ∧
      BrowserRun b (internal++[.host (.tf [.i32,.i32,.i32,.i32] []) 2
        [.int32 kind,.int32 a,.int32 x,.int32 c] reply.store reply.values])
        ⟨s,f,vToEList [.int32 kind,.int32 a,.int32 x,.int32 c]++[.basic (.call 2)],w⟩
        ⟨reply.store,f,vToEList reply.values,reply.world⟩ := by
  have outcome := event_outcome_matches b s w count n kind a x c limit
    countLookup countValue countBound accepted
  have response : BrowserResponse b (.tf [.i32,.i32,.i32,.i32] []) 2
      [.int32 kind,.int32 a,.int32 x,.int32 c] s w reply := by
    refine ⟨rfl,?_⟩
    rw [←browser_outcome_normal_projection,←outcome,normal]
    rfl
  exact browser_call_execution b s f w 2 address 2 [.i32,.i32,.i32,.i32] []
    [.int32 kind,.int32 a,.int32 x,.int32 c] reply binding closure rfl response

/-- A signed event fault follows the actual typed event import invocation.
Earlier writes are retained and no normal resumption is invented. -/
theorem event_call_failed_execution (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (address : Nat) (count : Global) (n kind a x c : I32) (limit : Nat)
    (observation : HostFaultObservation)
    (binding : f.inst.funcs[2]?=some address)
    (closure : s.funcs[address]?=some (.funcHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)))
    (countLookup : s.globals[b.countAddress]?=some count) (countValue : count.val=.int32 n)
    (countBound : n.toNat≤limit) (accepted : limit≤1000000)
    (failed : eventOutcome b s w kind a x c=some (.failed observation)) :
    BrowserFailedExecution b
      ⟨s,f,vToEList [.int32 kind,.int32 a,.int32 x,.int32 c]++[.basic (.call 2)],w⟩ observation := by
  have core := call_host_boundary s f 2 address 2 [.i32,.i32,.i32,.i32] []
    [.int32 kind,.int32 a,.int32 x,.int32 c] binding closure rfl
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans core b w
  refine ⟨actions,⟨s,f,[.callHost (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)
    [.int32 kind,.int32 a,.int32 x,.int32 c]],w⟩,run,?_⟩
  refine ⟨.tf [.i32,.i32,.i32,.i32] [],2,[.int32 kind,.int32 a,.int32 x,.int32 c],
    .base [] [],?_,rfl,?_⟩
  · exact to_of_val (.callHostV (.tf [.i32,.i32,.i32,.i32] []) (.hostfuncidx 2)
      [.int32 kind,.int32 a,.int32 x,.int32 c] (.base [] []))
  · rw [←event_outcome_matches b s w count n kind a x c limit
      countLookup countValue countBound accepted]
    exact failed

end SectorLisp.WasmBridge.SignedHost
#print axioms SectorLisp.WasmBridge.SignedHost.mutation_outcome_matches
#print axioms SectorLisp.WasmBridge.SignedHost.mutations_outcome_matches
#print axioms SectorLisp.WasmBridge.SignedHost.event_outcome_matches
#print axioms SectorLisp.WasmBridge.SignedHost.event_call_execution
#print axioms SectorLisp.WasmBridge.SignedHost.event_call_failed_execution
