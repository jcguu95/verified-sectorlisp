import SectorLispWasm.BrowserHostGlobalFrame
import SectorLispWasm.HostFaultExecution

namespace SectorLisp.WasmBridge.GlobalFrameExecution
open Wasm SlispCompiler.Wasm

/-- Every real typed normal host step preserves the complete globals. -/
theorem host_step_globals (b : HostBindings) (c d : BrowserConfig)
    (tf : FunctionType) (index : Nat) (args : List Wasm.Value)
    (store : StoreRecord) (values : List Wasm.Value)
    (step : BrowserStep b (.host tf index args store values) c d) :
    d.store.globals=c.store.globals := by
  cases step with
  | @host s f es w hostType hostIndex hostArgs hole reply pending response =>
    have outcome : browserOutcome b index args s w=some (.normal reply) := by
      unfold browserOutcome
      rw [response.2]
    exact SignedHost.browser_outcome_globals b index args s w (.normal reply) outcome

/-- A real pending exception retains the complete boundary globals. It does
not supply a host return or resume the native machine. -/
theorem fault_at_globals (b : HostBindings) (pending : BrowserConfig)
    (observation : HostFaultObservation) (fault : BrowserFaultAt b pending observation) :
    observation.store.globals=pending.store.globals := by
  obtain ⟨tf,index,args,hole,value,typed,outcome⟩ := fault
  exact SignedHost.browser_outcome_globals b index args pending.store pending.world
    (.failed observation) outcome

private theorem update_shape (s out : StoreRecord) (inst : Instance) (index : Nat)
    (value : Wasm.Value) (computed : supdateGlob s inst index value=some out) :
    ∃ address old, s.globals[address]?=some old ∧
      out.globals=s.globals.set address {old with val := value} := by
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
      exact ⟨address,old,found,rfl⟩

/-- Every native Core step either preserves the entire globals or performs
exactly one in-bounds global replacement. This covers label/local contexts,
invocation, memory growth/writes and all native trap-producing steps. -/
theorem reduce_globals (s out : StoreRecord) (f after : Frame)
    (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
    out.globals=s.globals ∨ ∃ address old value, s.globals[address]?=some old ∧
      out.globals=s.globals.set address {old with val := value} := by
  induction step <;> try exact Or.inl rfl
  case setGlobal s f index value out computed =>
    obtain ⟨address,old,found,shape⟩ := update_shape s out f.inst index value computed
    exact Or.inr ⟨address,old,value,found,shape⟩
  case label step before after ih => exact ih
  case «local» step ih => exact ih

/-- The same global-update classification holds for every actual browser step;
all imported host steps take the unchanged branch. -/
theorem browser_step_globals (b : HostBindings) (action : BrowserAction)
    (c d : BrowserConfig) (step : BrowserStep b action c d) :
    d.store.globals=c.store.globals ∨ ∃ address old value,
      c.store.globals[address]?=some old ∧
      d.store.globals=c.store.globals.set address {old with val := value} := by
  cases step with
  | internal native => exact reduce_globals _ _ _ _ _ _ native
  | @host s f es w hostType hostIndex hostArgs hole reply pending response =>
    left
    have outcome : browserOutcome b hostIndex hostArgs s w=some (.normal reply) := by
      unfold browserOutcome
      rw [response.2]
    exact SignedHost.browser_outcome_globals b hostIndex hostArgs s w (.normal reply) outcome

/-- An exact sequence of in-bounds native global writes. Host calls contribute
no global write. This records updates without imposing a numerical invariant. -/
inductive GlobalWrites : List Global → List Global → Prop where
  | refl (globals : List Global) : GlobalWrites globals globals
  | tail {initial current : List Global} (path : GlobalWrites initial current)
      (address : Nat) (old : Global) (value : Wasm.Value)
      (found : current[address]?=some old) :
      GlobalWrites initial (current.set address {old with val := value})

/-- Every actual Core/host prefix admits an exact in-bounds global-write path,
including arbitrary recursion, contexts, growth and native failure prefixes. -/
theorem browser_run_globals (b : HostBindings) (actions : List BrowserAction)
    (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
    GlobalWrites initial.store.globals final.store.globals := by
  induction run with
  | refl c => exact .refl c.store.globals
  | @tail acts action c d e path step ih =>
    rcases browser_step_globals b action d e step with unchanged | changed
    · rw [unchanged]
      exact ih
    · obtain ⟨address,old,value,found,shape⟩ := changed
      rw [shape]
      exact .tail ih address old value found

/-- A complete host-failed execution has the same global-write path as its
actual prefix. The terminal exception adds no global update or resumption. -/
theorem failed_execution_globals (b : HostBindings) (initial : BrowserConfig)
    (observation : HostFaultObservation)
    (failed : BrowserFailedExecution b initial observation) :
    GlobalWrites initial.store.globals observation.store.globals := by
  obtain ⟨actions,pending,run,fault⟩ := failed
  rw [fault_at_globals b pending observation fault]
  exact browser_run_globals b actions initial pending run

end SectorLisp.WasmBridge.GlobalFrameExecution
#print axioms SectorLisp.WasmBridge.GlobalFrameExecution.host_step_globals
#print axioms SectorLisp.WasmBridge.GlobalFrameExecution.fault_at_globals
#print axioms SectorLisp.WasmBridge.GlobalFrameExecution.reduce_globals
#print axioms SectorLisp.WasmBridge.GlobalFrameExecution.browser_step_globals

#print axioms SectorLisp.WasmBridge.GlobalFrameExecution.browser_run_globals
#print axioms SectorLisp.WasmBridge.GlobalFrameExecution.failed_execution_globals
