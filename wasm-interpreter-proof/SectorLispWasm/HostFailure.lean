import SectorLispWasm.HostExecution

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- A real pending host call whose exact browser import has no reply has no
Core step or host resumption. This includes abort and output/event exhaustion;
it is a terminal failure, not a normal successful result. -/
theorem browser_failure_step_impossible (b : HostBindings) (s : StoreRecord)
    (f : Frame) (w : HostWorld) (code : List AdministrativeInstruction)
    (tf : FunctionType) (index : Nat) (args : List Wasm.Value) (hole : Llholed)
    (pending : toVal code=some (.callHostV tf (.hostfuncidx index) args hole))
    (failed : browserReply b index args s w=none) :
    ∀ action out, ¬BrowserStep b action ⟨s,f,code,w⟩ out := by
  intro action out step
  cases step with
  | internal core =>
    have none := val_head_stuck_reduce core
    rw [pending] at none
    cases none
  | host pending' response =>
    have equal := Option.some.inj (pending.symm.trans pending')
    cases equal
    have reply := response.2
    rw [failed] at reply
    cases reply

/-- Starting from a terminal configuration, the only BrowserRun is the empty
run to that same configuration. No arbitrary successful continuation exists. -/
theorem browser_run_terminal {b : HostBindings} {c d : BrowserConfig}
    {actions : List BrowserAction} (run : BrowserRun b actions c d)
    (blocked : ∀ action out, ¬BrowserStep b action c out) :
    actions=[] ∧ d=c := by
  have terminal : ∀ {actions c d}, BrowserRun b actions c d →
      (∀ action out, ¬BrowserStep b action c out) → actions=[] ∧ d=c := by
    intro actions c d path
    induction path with
    | refl => intro blocked;exact ⟨rfl,rfl⟩
    | tail path step ih =>
      intro blocked
      obtain ⟨rfl,rfl⟩ := ih blocked
      exact False.elim (blocked _ _ step)
  exact terminal run blocked

/-- Abort import4 cannot be resumed in any real pending caller context. Its
exact code/detail arguments and current store/world are retained. -/
theorem browser_abort_terminal (b : HostBindings) (s : StoreRecord) (f : Frame)
    (w : HostWorld) (code : List AdministrativeInstruction) (reason detail : I32)
    (hole : Llholed)
    (pending : toVal code=some (.callHostV (.tf [.i32,.i32] []) (.hostfuncidx 4)
      [.int32 reason,.int32 detail] hole)) {actions : List BrowserAction} {out : BrowserConfig}
    (run : BrowserRun b actions ⟨s,f,code,w⟩ out) :
    actions=[] ∧ out=⟨s,f,code,w⟩ := by
  exact browser_run_terminal run (browser_failure_step_impossible b s f w code _ 4 _ hole
    pending (browser_abort_no_reply b s w reason detail))

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.browser_failure_step_impossible
#print axioms SectorLisp.WasmBridge.browser_run_terminal
#print axioms SectorLisp.WasmBridge.browser_abort_terminal
