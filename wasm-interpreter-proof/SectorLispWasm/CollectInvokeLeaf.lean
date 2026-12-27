import SectorLispWasm.CollectInvokeOwners
namespace SectorLisp.WasmBridge.CollectInvokeLeaf
open Wasm
/-- The same direct scope slice exposes exact collect arguments and the created
callee frame/body. Only label contexts intervene, so the caller frame is unchanged. -/
theorem direct_leaf {frame after : Frame} {code next : List AdministrativeInstruction}
 (direct : CollectInvokeOwners.DirectInvoke16 frame code after next) :
 after=frame ∧ ∃ args arity created body,
 JournalFrameOrigins.CoreSlice frame code after next frame (vToEList args++[.invoke 16]) frame [.local arity created body] := by
 induction direct with
 | leaf created args arity body => exact ⟨rfl,args,arity,created,body,.refl _ _ _ _⟩
 | context filled refilled inner ih =>
  obtain ⟨equal,args,arity,created,body,slice⟩ := ih
  exact ⟨equal,args,arity,created,body,.trans (.label filled refilled) slice⟩

/-- The same observed innermost caller20 scope exposes the actual invoke16
argument slice inside the enclosing source/result step, with its stateful history. -/
theorem owned_leaf_caller (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records root parent)
 {outer outerAfter : Frame} {whole final : List AdministrativeInstruction}
 (owned : CollectInvokeOwners.OwnedInvoke16 b records RepairedInitialization.allocated.funcs
  parent.store parent.world outer whole outerAfter final) :
 ∃ callerArity frame code after next callerRecord initialStore initialFrame start args calleeArity created body,
 callerRecord∈records ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 callerArity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved callerRecord 20 callerArity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,callerRecord.before.world⟩
  ⟨parent.store,frame,code,parent.world⟩) ∧
 JournalFrameOrigins.CoreSlice outer whole outerAfter final frame code after next ∧
 CollectInvokeOwners.DirectInvoke16 frame code after next ∧ after=frame ∧
 JournalFrameOrigins.CoreSlice outer whole outerAfter final frame (vToEList args++[.invoke 16]) frame [.local calleeArity created body] := by
 obtain ⟨callerArity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,member,entry,located,path,slice,direct⟩ :=
  CollectInvokeOwners.owned_slice_caller b root rootFuncs rootTables rootFrame rootCode records parent journal owned
 obtain ⟨equal,args,calleeArity,created,body,leaf⟩ := direct_leaf direct
 exact ⟨callerArity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,args,calleeArity,created,body,
  member,entry,located,path,slice,direct,equal,.trans slice leaf⟩
end SectorLisp.WasmBridge.CollectInvokeLeaf
#print axioms SectorLisp.WasmBridge.CollectInvokeLeaf.direct_leaf
#print axioms SectorLisp.WasmBridge.CollectInvokeLeaf.owned_leaf_caller
