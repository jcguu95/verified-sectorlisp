import SectorLispWasm.HostFaultExecution
import SectorLispWasm.HostContext

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- An external fault retains the suspended suffix without executing it. -/
theorem BrowserFaultAt.append {b : HostBindings} {c : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFaultAt b c observation)
    (suffix : List AdministrativeInstruction) :
    BrowserFaultAt b (appendBrowserConfig c suffix) observation := by
  obtain ⟨tf,index,args,hole,pending,typed,outcome⟩ := fault
  refine ⟨tf,index,args,llhAppend hole suffix,?_,typed,outcome⟩
  have source : c.code=llfill hole [.callHost tf (.hostfuncidx index) args] :=
    (of_to_val _ _ pending).symm
  change toVal (c.code++suffix)=_
  rw [source,←llfill_append_suffix]
  exact to_of_val (.callHostV tf (.hostfuncidx index) args (llhAppend hole suffix))

/-- A host exception preserves the original saved label continuation. -/
theorem BrowserFaultAt.label {b : HostBindings} {c : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFaultAt b c observation)
    (n : Nat) (cont : List AdministrativeInstruction) :
    BrowserFaultAt b (labelBrowserConfig c n cont) observation := by
  obtain ⟨tf,index,args,hole,pending,typed,outcome⟩ := fault
  refine ⟨tf,index,args,.label [] n cont hole [],?_,typed,outcome⟩
  have source : c.code=llfill hole [.callHost tf (.hostfuncidx index) args] :=
    (of_to_val _ _ pending).symm
  change toVal [.label n cont c.code]=_
  rw [source]
  exact to_of_val (.callHostV tf (.hostfuncidx index) args (.label [] n cont hole []))

/-- The caller frame is suspended at failure; no exception return is invented. -/
theorem BrowserFaultAt.native {b : HostBindings} {c : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFaultAt b c observation)
    (caller : Frame) (n : Nat) :
    BrowserFaultAt b (nativeBrowserConfig c caller n) observation := by
  obtain ⟨tf,index,args,hole,pending,typed,outcome⟩ := fault
  refine ⟨tf,index,args,.local [] n c.frame hole [],?_,typed,outcome⟩
  have source : c.code=llfill hole [.callHost tf (.hostfuncidx index) args] :=
    (of_to_val _ _ pending).symm
  change toVal [.local n c.frame c.code]=_
  rw [source]
  exact to_of_val (.callHostV tf (.hostfuncidx index) args (.local [] n c.frame hole []))

/-- Compose an already constructed normal beforeRun with the first failed import.
This is a composition rule, not a concrete interpreter correctness premise. -/
theorem BrowserFailedExecution.before {b : HostBindings} {initial middle : BrowserConfig}
    {observation : HostFaultObservation} {actions : List BrowserAction}
    (fault : BrowserFailedExecution b middle observation)
    (beforeRun : BrowserRun b actions initial middle) : BrowserFailedExecution b initial observation := by
  obtain ⟨later,pending,run,failed⟩ := fault
  exact ⟨actions++later,pending,browser_run_trans beforeRun run,failed⟩

theorem BrowserFailedExecution.append {b : HostBindings} {initial : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFailedExecution b initial observation)
    (suffix : List AdministrativeInstruction) :
    BrowserFailedExecution b (appendBrowserConfig initial suffix) observation := by
  obtain ⟨actions,pending,run,failed⟩ := fault
  exact ⟨actions,appendBrowserConfig pending suffix,browser_run_append run suffix,failed.append suffix⟩

theorem BrowserFailedExecution.label {b : HostBindings} {initial : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFailedExecution b initial observation)
    (n : Nat) (cont : List AdministrativeInstruction) :
    BrowserFailedExecution b (labelBrowserConfig initial n cont) observation := by
  obtain ⟨actions,pending,run,failed⟩ := fault
  exact ⟨actions,labelBrowserConfig pending n cont,browser_run_label run n cont,failed.label n cont⟩

theorem BrowserFailedExecution.native {b : HostBindings} {initial : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFailedExecution b initial observation)
    (caller : Frame) (n : Nat) :
    BrowserFailedExecution b (nativeBrowserConfig initial caller n) observation := by
  obtain ⟨actions,pending,run,failed⟩ := fault
  exact ⟨actions,nativeBrowserConfig pending caller n,browser_run_native run caller n,failed.native caller n⟩

/-- Lift a constructed body exception through actual call/invoke/local/label.
Concrete entry theorems below must construct the body path independently. -/
theorem call_native_failed_execution (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (index address : Nat) (params results locals : List ValueType)
    (body : Wasm.Expr) (args : List Wasm.Value) (world : HostWorld) (observation : HostFaultObservation)
    (lookup : caller.inst.funcs[index]?=some address)
    (closure : s.funcs[address]?=some (.funcNative inst (.tf params results) locals body))
    (arguments : args.length=params.length)
    (bodyFault : BrowserFailedExecution b
      ⟨s,⟨args++nZeros locals,inst⟩,toEList body,world⟩ observation) :
    BrowserFailedExecution b ⟨s,caller,vToEList args++[.basic (.call index)],world⟩ observation := by
  let entry : Frame := ⟨args++nZeros locals,inst⟩
  have call : ReduceTuple (s,caller,vToEList args++[.basic (.call index)])
      (s,caller,vToEList args++[.invoke address]) := by
    simpa only [ReduceTuple,List.append_nil] using
      reduce_context (Reduce.call lookup) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,caller,vToEList args++[.invoke address])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) :=
    Reduce.invokeNative (.funcNative inst (.tf params results) locals body)
      params locals args args.length locals.length (nZeros locals) inst
      closure rfl rfl rfl rfl arguments.symm rfl rfl rfl rfl
  have beforeRun : ReduceTrans (s,caller,vToEList args++[.basic (.call index)])
      (s,caller,[.local results.length entry [.label results.length [] (toEList body)]]) :=
    .tail (.tail .refl call) invoke
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans beforeRun b world
  exact ((bodyFault.label results.length []).native caller results.length).before run

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.BrowserFaultAt.append
#print axioms SectorLisp.WasmBridge.BrowserFaultAt.label
#print axioms SectorLisp.WasmBridge.BrowserFaultAt.native
#print axioms SectorLisp.WasmBridge.BrowserFailedExecution.before
#print axioms SectorLisp.WasmBridge.BrowserFailedExecution.append
#print axioms SectorLisp.WasmBridge.BrowserFailedExecution.label
#print axioms SectorLisp.WasmBridge.BrowserFailedExecution.native
#print axioms SectorLisp.WasmBridge.call_native_failed_execution
