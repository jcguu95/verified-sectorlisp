import SectorLispWasm.GlobalFrameExecution

namespace SectorLisp.WasmBridge.SignedHost
open Wasm SlispCompiler.Wasm

private theorem unsigned_mutation_globals (b : HostBindings) (s : StoreRecord) (u : HostMutation)
    (result : MutationOutcome) (computed : hostMutationOutcome b s u=some result) :
    (mutationStore result).funcs=s.funcs := by
  unfold hostMutationOutcome at computed
  cases countLookup : s.globals[b.countAddress]? with
  | none => simp [countLookup] at computed
  | some count =>
    cases countValue : count.val <;> simp [countLookup,countValue] at computed
    rename_i n
    by_cases outside : u.cell≥n.toNat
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

/-- Every existing-model mutation list preserves the entire function list, including
failed outcomes after arbitrary earlier writes. No count/capacity bound or
successful mutation premise is required. -/
private theorem unsigned_mutations_globals (b : HostBindings) (s : StoreRecord) (event : Nat)
    (us : List HostMutation) (result : MutationOutcome)
    (computed : hostMutationsOutcome b event us s=some result) :
    (mutationStore result).funcs=s.funcs := by
  induction us generalizing s with
  | nil =>
    simp only [hostMutationsOutcome,Option.some.injEq] at computed
    subst result
    rfl
  | cons u us ih =>
    by_cases selected : u.event=event
    · cases single : hostMutationOutcome b s u with
      | none => simp [hostMutationsOutcome,selected,single] at computed
      | some first =>
        cases first with
        | failed out reason =>
          simp [hostMutationsOutcome,selected,single] at computed
          subst result
          exact unsigned_mutation_globals b s u (.failed out reason) single
        | normal next =>
          have globals := unsigned_mutation_globals b s u (.normal next) single
          have later : hostMutationsOutcome b event us next=some result := by
            simpa [hostMutationsOutcome,selected,single] using computed
          exact (ih next later).trans globals
    · apply ih s
      simpa [hostMutationsOutcome,selected] using computed


private theorem reply_globals (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) (reply : HostReply)
    (computed : browserReply b index args s w=some reply) : reply.store.funcs=s.funcs := by
  unfold browserReply at computed
  split at computed
  · split at computed <;> simp_all <;> subst reply <;> rfl
  · split at computed <;> simp_all <;> subst reply <;> rfl
  · rename_i kind a x c
    cases mutations : applyHostMutations b w.events.length w.mutations s with
    | none => simp [mutations] at computed
    | some out =>
      have projected := host_mutations_normal_projection b w.events.length w.mutations s
      rw [mutations] at projected
      cases detailed : hostMutationsOutcome b w.events.length w.mutations s with
      | none => simp [detailed,mutationNormal] at projected
      | some outcome =>
        cases outcome with
        | failed store reason => simp [detailed,mutationNormal] at projected
        | normal store =>
          simp [detailed,mutationNormal] at projected
          subst store
          have frame := unsigned_mutations_globals b s w.events.length w.mutations (.normal out) detailed
          by_cases room : w.events.length<524288
          · simp [mutations,room] at computed
            subst reply
            exact frame
          · simp [mutations,room] at computed
  · split at computed <;> simp_all <;> subst reply <;> rfl
  · simp_all

private theorem fault_globals (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) (observation : HostFaultObservation)
    (computed : browserFault b index args s w=some observation) : observation.store.funcs=s.funcs := by
  unfold browserFault at computed
  split at computed
  · split at computed <;> simp_all <;> subst observation <;> rfl
  · rename_i kind a x c
    cases mutations : hostMutationsOutcome b w.events.length w.mutations s with
    | none => simp [mutations] at computed
    | some outcome =>
      have frame := unsigned_mutations_globals b s w.events.length w.mutations outcome mutations
      cases outcome with
      | failed out reason =>
        simp [mutations] at computed
        subst observation
        exact frame
      | normal out =>
        by_cases room : w.events.length<524288
        · simp [mutations,room] at computed
        · simp [mutations,room] at computed
          subst observation
          exact frame
  · simp_all <;> subst observation <;> rfl
  · simp_all <;> subst observation <;> rfl

/-- Every computed browser import outcome preserves the complete function list.
This includes all five typed imports, malformed/unsupported cases being absent,
normal replies, output/event-limit faults, mutation faults and abort. No count
or memory-capacity bound is needed. -/
theorem browser_outcome_funcs (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) (result : HostOutcome)
    (computed : browserOutcome b index args s w=some result) :
    (outcomeStore result).funcs=s.funcs := by
  unfold browserOutcome at computed
  cases reply : browserReply b index args s w with
  | some response =>
    simp [reply] at computed
    subst result
    exact reply_globals b index args s w response reply
  | none =>
    cases fault : browserFault b index args s w with
    | none => simp [reply,fault] at computed
    | some observation =>
      simp [reply,fault] at computed
      subst result
      exact fault_globals b index args s w observation fault

end SectorLisp.WasmBridge.SignedHost
#print axioms SectorLisp.WasmBridge.SignedHost.browser_outcome_funcs

namespace SectorLisp.WasmBridge.StoreFunctionFrames
open Wasm SlispCompiler.Wasm

private theorem update_funcs (s out : StoreRecord) (inst : Instance) (index : Nat)
    (value : Wasm.Value) (computed : supdateGlob s inst index value=some out) :
    out.funcs=s.funcs := by
  cases binding : inst.globs[index]? with
  | none => simp [supdateGlob,sglobInd,optionBind,binding] at computed
  | some address =>
    cases found : s.globals[address]? with
    | none => simp [supdateGlob,sglobInd,optionBind,binding,supdateGlobS,found] at computed
    | some old =>
      have actual := global_write_success s inst index address old value binding found
      rw [actual] at computed
      simp only [Option.some.injEq] at computed
      subst out
      rfl

/-- Every actual Core reduction preserves the entire function-closure list,
including global/memory updates, growth, invocation and nested contexts. -/
theorem reduce_funcs (s out : StoreRecord) (f after : Frame)
    (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
    out.funcs=s.funcs := by
  induction step <;> try rfl
  case setGlobal s f index value out computed => exact update_funcs s out f.inst index value computed
  case label step before after ih => exact ih
  case «local» step ih => exact ih

/-- Every real browser step preserves function closures, including all typed
normal host returns; no imported reply is arbitrary. -/
theorem browser_step_funcs (b : HostBindings) (action : BrowserAction)
    (c d : BrowserConfig) (step : BrowserStep b action c d) :
    d.store.funcs=c.store.funcs := by
  cases step with
  | internal native => exact reduce_funcs _ _ _ _ _ _ native
  | @host s f es w hostType hostIndex hostArgs hole reply pending response =>
    have outcome : browserOutcome b hostIndex hostArgs s w=some (.normal reply) := by
      unfold browserOutcome
      rw [response.2]
    exact SignedHost.browser_outcome_funcs b hostIndex hostArgs s w (.normal reply) outcome

/-- The initial closure list is unchanged through every actual finite prefix,
without successful-source-program or count/capacity assumptions. -/
theorem browser_run_funcs (b : HostBindings) (actions : List BrowserAction)
    (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
    final.store.funcs=initial.store.funcs := by
  induction run with
  | refl c => rfl
  | @tail acts action c d e path step ih =>
    exact (browser_step_funcs b action d e step).trans ih

/-- A terminal host fault preserves the pending closure list and never
supplies a normal return or native resumption. -/
theorem fault_at_funcs (b : HostBindings) (pending : BrowserConfig)
    (observation : HostFaultObservation) (fault : BrowserFaultAt b pending observation) :
    observation.store.funcs=pending.store.funcs := by
  obtain ⟨tf,index,args,hole,value,typed,outcome⟩ := fault
  exact SignedHost.browser_outcome_funcs b index args pending.store pending.world
    (.failed observation) outcome

/-- Even a full actual host-failed execution retains the original closures. -/
theorem failed_execution_funcs (b : HostBindings) (initial : BrowserConfig)
    (observation : HostFaultObservation)
    (failed : BrowserFailedExecution b initial observation) :
    observation.store.funcs=initial.store.funcs := by
  obtain ⟨actions,pending,run,fault⟩ := failed
  exact (fault_at_funcs b pending observation fault).trans (browser_run_funcs b actions initial pending run)

end SectorLisp.WasmBridge.StoreFunctionFrames
#print axioms SectorLisp.WasmBridge.StoreFunctionFrames.reduce_funcs
#print axioms SectorLisp.WasmBridge.StoreFunctionFrames.browser_step_funcs
#print axioms SectorLisp.WasmBridge.StoreFunctionFrames.browser_run_funcs
#print axioms SectorLisp.WasmBridge.StoreFunctionFrames.fault_at_funcs
#print axioms SectorLisp.WasmBridge.StoreFunctionFrames.failed_execution_funcs
