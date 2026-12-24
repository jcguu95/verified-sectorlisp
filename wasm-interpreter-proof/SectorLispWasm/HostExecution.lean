import SectorLispWasm.HostModel
import SectorLispWasm.Calls
import IrisWasm.Denotational.Correspondence
import IrisWasm.Helpers.Prelude.IrisWasmLangProperties

namespace SectorLisp.WasmBridge
open Wasm IrisWasm IrisWasm.Denotational

structure BrowserConfig where
  store : StoreRecord
  frame : Frame
  code : List AdministrativeInstruction
  world : HostWorld

inductive BrowserAction where
  | internal
  | host (tf : FunctionType) (index : Nat) (args : List Wasm.Value)
      (store : StoreRecord) (values : List Wasm.Value)

/-- The actual resumption label includes the host's exact store and result syntax. -/
def browserActionLabel : BrowserAction → CTree.Label HostCallE
  | .internal => .tau
  | .host tf index args s values => .obs (tf,.hostfuncidx index,args) (s,vToEList values)

/-- Preserve Core reductions; add only typed browser replies at real pending host boundaries. -/
inductive BrowserStep (b : HostBindings) : BrowserAction → BrowserConfig → BrowserConfig → Prop
  | internal {s s' : StoreRecord} {f f' : Frame} {es es' : List AdministrativeInstruction} {w : HostWorld}
      (step : Reduce s f es s' f' es') :
      BrowserStep b .internal ⟨s,f,es,w⟩ ⟨s',f',es',w⟩
  | host {s : StoreRecord} {f : Frame} {es : List AdministrativeInstruction} {w : HostWorld}
      {tf : FunctionType} {index : Nat} {args : List Wasm.Value} {lh : Llholed} {reply : HostReply}
      (pending : toVal es = some (.callHostV tf (.hostfuncidx index) args lh))
      (response : BrowserResponse b tf index args s w reply) :
      BrowserStep b (.host tf index args reply.store reply.values) ⟨s,f,es,w⟩
        ⟨reply.store,f,llfill lh (vToEList reply.values),reply.world⟩

inductive BrowserRun (b : HostBindings) : List BrowserAction → BrowserConfig → BrowserConfig → Prop
  | refl (c : BrowserConfig) : BrowserRun b [] c c
  | tail {acts : List BrowserAction} {a : BrowserAction} {c d e : BrowserConfig}
      (path : BrowserRun b acts c d) (step : BrowserStep b a d e) : BrowserRun b (acts ++ [a]) c e

/-- Every modeled step is a transition of the selected foundation's native resumption.
Host assumptions constrain its external answers; they do not replace Wasm execution. -/
theorem browser_step_denote {b : HostBindings} {a : BrowserAction} {c d : BrowserConfig}
    (step : BrowserStep b a c d) :
    CTree.trans (browserActionLabel a) (denote (c.code,stateOf c.store c.frame))
      (denote (d.code,stateOf d.store d.frame)) := by
  cases step with
  | internal h =>
    apply denote_tau_iff.mpr
    exact ⟨_,⟨h,rfl,rfl⟩,rfl⟩
  | host pending response =>
    exact denote_host_iff.mpr ⟨_,pending,rfl⟩

/-- The visible host return uses precisely the context saved by Iris-Wasm. -/
theorem browser_host_resume (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (tf : FunctionType) (index : Nat) (args : List Wasm.Value) (lh : Llholed) (reply : HostReply)
    (response : BrowserResponse b tf index args s w reply) :
    BrowserStep b (.host tf index args reply.store reply.values)
      ⟨s,f,llfill lh [.callHost tf (.hostfuncidx index) args],w⟩
      ⟨reply.store,f,llfill lh (vToEList reply.values),reply.world⟩ := by
  apply BrowserStep.host _ response
  exact to_of_val (.callHostV tf (.hostfuncidx index) args lh)

/-- Direct call and host invocation are actual Core machine steps, before any external answer. -/
theorem call_host_boundary (s : StoreRecord) (f : Frame) (index address host : Nat)
    (params results : List ValueType) (args : List Wasm.Value)
    (binding : f.inst.funcs[index]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf params results) (.hostfuncidx host)))
    (arguments : args.length = params.length) :
    ReduceTrans (s,f,vToEList args ++ [.basic (.call index)])
      (s,f,[.callHost (.tf params results) (.hostfuncidx host) args]) := by
  have callStep : ReduceTuple (s,f,vToEList args ++ [.basic (.call index)])
      (s,f,vToEList args ++ [.invoke address]) := by
    simpa only [ReduceTuple,List.append_nil] using
      reduce_context (Reduce.call binding) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,f,vToEList args ++ [.invoke address])
      (s,f,[.callHost (.tf params results) (.hostfuncidx host) args]) :=
    Reduce.invokeHost (.funcHost (.tf params results) (.hostfuncidx host)) results.length args.length
      closure rfl rfl rfl arguments.symm rfl
  exact .tail (.tail .refl callStep) invoke

/-- Reuse any already-proved Core execution without changing its machine path or host world. -/
theorem browser_run_of_reduceTrans {s s' : StoreRecord} {f f' : Frame}
    {es es' : List AdministrativeInstruction} (path : ReduceTrans (s,f,es) (s',f',es'))
    (b : HostBindings) (w : HostWorld) :
    ∃ acts, BrowserRun b acts ⟨s,f,es,w⟩ ⟨s',f',es',w⟩ ∧ ∀ a ∈ acts, a = .internal := by
  have lift : ∀ {u v : StoreRecord × Frame × List AdministrativeInstruction}, ReduceTrans u v →
      ∃ acts, BrowserRun b acts ⟨u.1,u.2.1,u.2.2,w⟩ ⟨v.1,v.2.1,v.2.2,w⟩ ∧ ∀ a ∈ acts, a = .internal := by
    intro u v h
    induction h with
    | refl => exact ⟨[],.refl _,by simp⟩
    | @tail d e hd he ih =>
      obtain ⟨acts,run,internal⟩ := ih
      rcases d with ⟨sd,fd,ed⟩
      rcases e with ⟨se,fe,ee⟩
      refine ⟨acts ++ [.internal],.tail run (.internal he),?_⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact internal a ha
      · simpa using ha
  exact lift path

/-- A full direct host call returns via its actual boundary, with the exact modeled answer. -/
theorem browser_call_execution (b : HostBindings) (s : StoreRecord) (f : Frame) (w : HostWorld)
    (index address host : Nat) (params results : List ValueType) (args : List Wasm.Value) (reply : HostReply)
    (binding : f.inst.funcs[index]? = some address)
    (closure : s.funcs[address]? = some (.funcHost (.tf params results) (.hostfuncidx host)))
    (arguments : args.length = params.length)
    (response : BrowserResponse b (.tf params results) host args s w reply) :
    ∃ internal, (∀ a ∈ internal, a = .internal) ∧
      BrowserRun b (internal ++ [.host (.tf params results) host args reply.store reply.values])
        ⟨s,f,vToEList args ++ [.basic (.call index)],w⟩ ⟨reply.store,f,vToEList reply.values,reply.world⟩ := by
  obtain ⟨acts,run,pure⟩ := browser_run_of_reduceTrans
    (call_host_boundary s f index address host params results args binding closure arguments) b w
  refine ⟨acts,pure,?_⟩
  have step := browser_host_resume b s f w (.tf params results) host args (.base [] []) reply response
  simpa only [llfill,vToEList,List.map_nil,List.nil_append,List.append_nil] using BrowserRun.tail run step

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_step_denote
#print axioms SectorLisp.WasmBridge.browser_host_resume
#print axioms SectorLisp.WasmBridge.call_host_boundary
#print axioms SectorLisp.WasmBridge.browser_run_of_reduceTrans
#print axioms SectorLisp.WasmBridge.browser_call_execution
