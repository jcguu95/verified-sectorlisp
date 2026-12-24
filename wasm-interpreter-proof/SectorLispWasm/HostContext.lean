import SectorLispWasm.HostExecution
import SectorLispWasm.Control

namespace SectorLisp.WasmBridge
open Wasm IrisWasm IrisWasm.Denotational

/-- Append a continuation outside the pending host's saved context. -/
theorem llfill_append_suffix (lh : Llholed) (es suffix : List AdministrativeInstruction) :
    llfill (llhAppend lh suffix) es = llfill lh es ++ suffix := by
  cases lh <;> simp [llhAppend,llfill,List.append_assoc]

def appendBrowserConfig (c : BrowserConfig) (suffix : List AdministrativeInstruction) : BrowserConfig :=
  {c with code := c.code ++ suffix}

def nativeBrowserConfig (c : BrowserConfig) (caller : Frame) (n : Nat) : BrowserConfig :=
  {c with frame := caller,code := [.local n c.frame c.code]}

/-- A host response cannot consume or discard the pending continuation. -/
theorem browser_step_append {b : HostBindings} {a : BrowserAction} {c d : BrowserConfig}
    (step : BrowserStep b a c d) (suffix : List AdministrativeInstruction) :
    BrowserStep b a (appendBrowserConfig c suffix) (appendBrowserConfig d suffix) := by
  cases step with
  | internal h => exact .internal (reduce_append h suffix)
  | @host s f es w tf index args lh reply pending response =>
    have source : es = llfill lh [.callHost tf (.hostfuncidx index) args] := (of_to_val _ _ pending).symm
    simp only [appendBrowserConfig,source]
    simpa only [llfill_append_suffix] using
      browser_host_resume b s f w tf index args (llhAppend lh suffix) reply response

/-- Host replies preserve suspended native frames, while propagating the returned store. -/
theorem browser_step_native {b : HostBindings} {a : BrowserAction} {c d : BrowserConfig}
    (step : BrowserStep b a c d) (caller : Frame) (n : Nat) :
    BrowserStep b a (nativeBrowserConfig c caller n) (nativeBrowserConfig d caller n) := by
  cases step with
  | internal h => exact .internal (Reduce.local h)
  | @host s f es w tf index args lh reply pending response =>
    have source : es = llfill lh [.callHost tf (.hostfuncidx index) args] := (of_to_val _ _ pending).symm
    simp only [nativeBrowserConfig,source]
    simpa only [llfill,vToEList,List.map_nil,List.nil_append,List.append_nil] using
      browser_host_resume b s caller w tf index args (.local [] n f lh []) reply response

theorem browser_run_append {b : HostBindings} {acts : List BrowserAction} {c d : BrowserConfig}
    (run : BrowserRun b acts c d) (suffix : List AdministrativeInstruction) :
    BrowserRun b acts (appendBrowserConfig c suffix) (appendBrowserConfig d suffix) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih (browser_step_append step suffix)

theorem browser_run_native {b : HostBindings} {acts : List BrowserAction} {c d : BrowserConfig}
    (run : BrowserRun b acts c d) (caller : Frame) (n : Nat) :
    BrowserRun b acts (nativeBrowserConfig c caller n) (nativeBrowserConfig d caller n) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih (browser_step_native step caller n)

/-- Concatenate complete machine/host paths in their original order. -/
theorem browser_run_trans {b : HostBindings} {first second : List BrowserAction} {c d e : BrowserConfig}
    (left : BrowserRun b first c d) (right : BrowserRun b second d e) : BrowserRun b (first ++ second) c e := by
  induction right with
  | refl => simpa only [List.append_nil] using left
  | tail _ step ih => simpa only [List.append_assoc] using BrowserRun.tail (ih left) step

def labelBrowserConfig (c : BrowserConfig) (n : Nat) (cont : List AdministrativeInstruction) : BrowserConfig :=
  {c with code := [.label n cont c.code]}

/-- Pending host calls retain labels and their continuations. -/
theorem browser_step_label {b : HostBindings} {a : BrowserAction} {c d : BrowserConfig}
    (step : BrowserStep b a c d) (n : Nat) (cont : List AdministrativeInstruction) :
    BrowserStep b a (labelBrowserConfig c n cont) (labelBrowserConfig d n cont) := by
  cases step with
  | internal h =>
    apply BrowserStep.internal
    exact Reduce.label _ _ 1 (.rec_ [] n cont (.base [] []) []) h
      (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])
  | @host s f es w tf index args lh reply pending response =>
    have source : es = llfill lh [.callHost tf (.hostfuncidx index) args] := (of_to_val _ _ pending).symm
    simp only [labelBrowserConfig,source]
    simpa only [llfill,vToEList,List.map_nil,List.nil_append,List.append_nil] using
      browser_host_resume b s f w tf index args (.label [] n cont lh []) reply response

theorem browser_run_label {b : HostBindings} {acts : List BrowserAction} {c d : BrowserConfig}
    (run : BrowserRun b acts c d) (n : Nat) (cont : List AdministrativeInstruction) :
    BrowserRun b acts (labelBrowserConfig c n cont) (labelBrowserConfig d n cont) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih (browser_step_label step n cont)

/-- A finite trace in the actual foundation resumption, retaining every silent and host step. -/
inductive ResumptionRun : List (CTree.Label HostCallE) → Tree (Val × State) → Tree (Val × State) → Prop
  | refl (t : Tree (Val × State)) : ResumptionRun [] t t
  | tail {labels : List (CTree.Label HostCallE)} {label : CTree.Label HostCallE}
      {t u v : Tree (Val × State)} (run : ResumptionRun labels t u) (step : CTree.trans label u v) :
      ResumptionRun (labels ++ [label]) t v

/-- Full composed paths, rather than only individual host answers, are real native traces. -/
theorem browser_run_denote {b : HostBindings} {acts : List BrowserAction} {c d : BrowserConfig}
    (run : BrowserRun b acts c d) :
    ResumptionRun (acts.map browserActionLabel) (denote (c.code,stateOf c.store c.frame))
      (denote (d.code,stateOf d.store d.frame)) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih => simpa only [List.map_append,List.map_cons,List.map_nil] using
      ResumptionRun.tail ih (browser_step_denote step)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.llfill_append_suffix
#print axioms SectorLisp.WasmBridge.browser_step_append
#print axioms SectorLisp.WasmBridge.browser_step_native
#print axioms SectorLisp.WasmBridge.browser_run_append
#print axioms SectorLisp.WasmBridge.browser_run_native
#print axioms SectorLisp.WasmBridge.browser_run_trans
#print axioms SectorLisp.WasmBridge.browser_run_denote

#print axioms SectorLisp.WasmBridge.browser_step_label
#print axioms SectorLisp.WasmBridge.browser_run_label
