import SectorLispWasm.PrintMutationFailure
import SectorLispWasm.NameModel
import SectorLispWasm.TickFailure

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- A failed import retains the real constant stack prefix saved by Iris-Wasm. -/
theorem BrowserFaultAt.values {b : HostBindings} {c : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFaultAt b c observation)
    (values : List Wasm.Value) : BrowserFaultAt b (valuesBrowserConfig c values) observation := by
  obtain ⟨tf,index,args,hole,pending,typed,outcome⟩ := fault
  refine ⟨tf,index,args,llhPushConst hole values,?_,typed,outcome⟩
  have source : c.code=llfill hole [.callHost tf (.hostfuncidx index) args] :=
    (of_to_val _ _ pending).symm
  change toVal (vToEList values++c.code)=_
  rw [source,←llfill_values]
  exact to_of_val (.callHostV tf (.hostfuncidx index) args (llhPushConst hole values))

/-- Preserve a constructed failed-import path with actual saved constant values;
the prefix is not consumed by a fabricated exception return. -/
theorem BrowserFailedExecution.values {b : HostBindings} {initial : BrowserConfig}
    {observation : HostFaultObservation} (fault : BrowserFailedExecution b initial observation)
    (values : List Wasm.Value) : BrowserFailedExecution b (valuesBrowserConfig initial values) observation := by
  obtain ⟨actions,pending,run,failed⟩ := fault
  exact ⟨actions,valuesBrowserConfig pending values,browser_run_values run values,failed.values values⟩

/-- A constructed actual abort path produces the same typed failed-import
observation used by the other interpreter failures, with exact reason/detail. -/
theorem AbortPath.failed_execution {s : StoreRecord} {f : Frame}
    {code : List AdministrativeInstruction} {reason detail : I32}
    (abort : AbortPath s f code reason detail) (b : HostBindings) (world : HostWorld) :
    BrowserFailedExecution b ⟨s,f,code,world⟩ ⟨s,world,.abort reason detail⟩ := by
  obtain ⟨out,hole,path,pending⟩ := abort
  obtain ⟨actions,run,_⟩ := browser_run_of_reduceTrans path b world
  refine ⟨actions,⟨s,f,out,world⟩,run,.tf [.i32,.i32] [],4,
    [.int32 reason,.int32 detail],hole,pending,rfl,?_⟩
  simp [browserOutcome,browserReply,browserFault]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.BrowserFaultAt.values
#print axioms SectorLisp.WasmBridge.BrowserFailedExecution.values
#print axioms SectorLisp.WasmBridge.AbortPath.failed_execution
