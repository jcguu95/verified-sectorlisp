import SectorLispWasm.HostModel

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

inductive MutationFault where
  | outsideHeap
  | outsideMemory
  deriving DecidableEq, Repr

/-- A failed mutation retains the store after all earlier successful writes. -/
inductive MutationOutcome where
  | normal (store : StoreRecord)
  | failed (store : StoreRecord) (reason : MutationFault)

def mutationNormal : Option MutationOutcome → Option StoreRecord
  | some (.normal s) => some s
  | _ => none

/-- Exact ordered guards for admitted Nat-indexed host mutations. Missing or
ill-typed exported bindings are unsupported, not fabricated JavaScript faults. -/
def hostMutationOutcome (b : HostBindings) (s : StoreRecord) (u : HostMutation) : Option MutationOutcome := do
  let count ← s.globals[b.countAddress]?
  let .int32 n := count.val | none
  if u.cell ≥ n.toNat then some (.failed s .outsideHeap) else do
    let m ← s.mems[b.memoryAddress]?
    let a := cellAddress u.cell + if u.cdr then 4 else 0
    if a+4 ≤ lengthMem m then
      some (.normal (updSMem s (updateListAt s.mems b.memoryAddress (wordMemory m a u.value))))
    else some (.failed s .outsideMemory)

def hostMutationsOutcome (b : HostBindings) (event : Nat) : List HostMutation → StoreRecord → Option MutationOutcome
  | [],s => some (.normal s)
  | u::us,s => do
      let result ← if u.event=event then hostMutationOutcome b s u else some (.normal s)
      match result with
      | .normal s' => hostMutationsOutcome b event us s'
      | .failed s' reason => some (.failed s' reason)

/-- The new failure observations preserve every existing single-mutation normal result. -/
theorem host_mutation_normal_projection (b : HostBindings) (s : StoreRecord) (u : HostMutation) :
    mutationNormal (hostMutationOutcome b s u)=applyHostMutation b s u := by
  unfold hostMutationOutcome applyHostMutation
  cases hc : s.globals[b.countAddress]? with
  | none => simp [hc,mutationNormal]
  | some count =>
    cases hv : count.val <;> simp [hc,hv,mutationNormal]
    rename_i n
    by_cases outside : u.cell≥n.toNat
    · simp [outside,mutationNormal]
    · simp only [outside,ite_false]
      dsimp only [Bind.bind,Option.bind]
      cases hm : s.mems[b.memoryAddress]? with
      | none => simp [hm,mutationNormal]
      | some m =>
        simp only [hm,Option.bind_some]
        by_cases room : (cellAddress u.cell + if u.cdr then 4 else 0)+4≤lengthMem m
        · simp [room,mutationNormal]
        · simp [room,mutationNormal]

/-- Ordered mutation normal results are exactly the previous model's results;
failed outcomes additionally retain the last store instead of discarding it. -/
theorem host_mutations_normal_projection (b : HostBindings) (event : Nat)
    (us : List HostMutation) (s : StoreRecord) :
    mutationNormal (hostMutationsOutcome b event us s)=applyHostMutations b event us s := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    by_cases selected : u.event=event
    · simp only [hostMutationsOutcome,applyHostMutations,selected,ite_true]
      rw [←host_mutation_normal_projection]
      cases result : hostMutationOutcome b s u with
      | none => simp [result,mutationNormal]
      | some outcome =>
        cases outcome with
        | normal s' => simpa [result,mutationNormal] using ih s'
        | failed s' reason => simp [result,mutationNormal]
    · simpa [hostMutationsOutcome,applyHostMutations,selected]
        using ih s

inductive HostFaultReason where
  | outputLimit
  | eventLimit
  | mutation (reason : MutationFault)
  | abort (code detail : I32)
  deriving DecidableEq, Repr

structure HostFaultObservation where
  store : StoreRecord
  world : HostWorld
  reason : HostFaultReason

/-- Exception observations at the existing five imports. Output/event pushes
precede limit errors; a mutation exception stops before event push. -/
def browserFault (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) : Option HostFaultObservation :=
  match index,args with
  | 1,[.int32 byte] =>
    if w.output.length<262144 then none else
      some ⟨s,{w with output := w.output++[byte]},.outputLimit⟩
  | 2,[.int32 kind,.int32 a,.int32 x,.int32 c] => do
    let result ← hostMutationsOutcome b w.events.length w.mutations s
    match result with
    | .failed s' reason => some ⟨s',w,.mutation reason⟩
    | .normal s' =>
      if w.events.length<524288 then none else
        some ⟨s',{w with events := w.events++[browserEvent kind a x c]},.eventLimit⟩
  | 4,[.int32 code,.int32 detail] => some ⟨s,w,.abort code detail⟩
  | _,_ => none

inductive HostOutcome where
  | normal (reply : HostReply)
  | failed (observation : HostFaultObservation)

def browserOutcome (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) : Option HostOutcome :=
  match browserReply b index args s w with
  | some reply => some (.normal reply)
  | none => (browserFault b index args s w).map HostOutcome.failed

def hostNormal : Option HostOutcome → Option HostReply
  | some (.normal reply) => some reply
  | _ => none

/-- All prior successful browser replies remain unchanged by failure observations. -/
theorem browser_outcome_normal_projection (b : HostBindings) (index : Nat)
    (args : List Wasm.Value) (s : StoreRecord) (w : HostWorld) :
    hostNormal (browserOutcome b index args s w)=browserReply b index args s w := by
  unfold browserOutcome
  cases reply : browserReply b index args s w with
  | some reply => rfl
  | none => cases browserFault b index args s w <;> rfl

/-- A write-limit exception retains the just-appended output word. -/
theorem browser_output_limit_observation (b : HostBindings) (s : StoreRecord) (w : HostWorld)
    (byte : I32) (full : 262144≤w.output.length) :
    browserOutcome b 1 [.int32 byte] s w=
      some (.failed ⟨s,{w with output := w.output++[byte]},.outputLimit⟩) := by
  simp [browserOutcome,browserReply,browserFault,show ¬w.output.length<262144 by omega]

/-- Event-limit exceptions retain the ordered mutations and just-appended event. -/
theorem browser_event_limit_observation (b : HostBindings) (s s' : StoreRecord) (w : HostWorld)
    (kind a x c : I32) (full : 524288≤w.events.length)
    (mutations : hostMutationsOutcome b w.events.length w.mutations s=some (.normal s')) :
    browserOutcome b 2 [.int32 kind,.int32 a,.int32 x,.int32 c] s w=
      some (.failed ⟨s',{w with events := w.events++[browserEvent kind a x c]},.eventLimit⟩) := by
  have old : applyHostMutations b w.events.length w.mutations s=some s' := by
    rw [←host_mutations_normal_projection,mutations];rfl
  simp [browserOutcome,browserReply,browserFault,mutations,old,show ¬w.events.length<524288 by omega]

/-- Mutation exceptions retain earlier writes and stop before any event push. -/
theorem browser_mutation_fault_observation (b : HostBindings) (s s' : StoreRecord) (w : HostWorld)
    (kind a x c : I32) (reason : MutationFault)
    (mutations : hostMutationsOutcome b w.events.length w.mutations s=some (.failed s' reason)) :
    browserOutcome b 2 [.int32 kind,.int32 a,.int32 x,.int32 c] s w=
      some (.failed ⟨s',w,.mutation reason⟩) := by
  have old : applyHostMutations b w.events.length w.mutations s=none := by
    rw [←host_mutations_normal_projection,mutations];rfl
  simp [browserOutcome,browserReply,browserFault,mutations,old]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.host_mutation_normal_projection
#print axioms SectorLisp.WasmBridge.host_mutations_normal_projection
#print axioms SectorLisp.WasmBridge.browser_outcome_normal_projection
#print axioms SectorLisp.WasmBridge.browser_output_limit_observation
#print axioms SectorLisp.WasmBridge.browser_event_limit_observation
#print axioms SectorLisp.WasmBridge.browser_mutation_fault_observation
