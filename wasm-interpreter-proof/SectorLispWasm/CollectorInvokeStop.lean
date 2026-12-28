import SectorLispWasm.CollectorArgumentEmbedding
namespace SectorLisp.WasmBridge.CollectorInvokeStop
open Wasm IrisWasm JournalFrameOrigins

/-- Once this caller invokes collector16 with its empty passive suffix, its
actual remaining scope cannot reach another direct16. Thus the specified
owned invocation is exactly the current source, not a later nested call. -/
theorem terminal (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (mark result : Wasm.Value) (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (instanceEq : caller.inst=RepairedInitialization.inst) (records : List StepRecord)
 (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,CollectorReadHistory.invokeCode mark result,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 records=[] ∧ current=⟨store,caller,CollectorReadHistory.invokeCode mark result,world⟩ := by
 rcases run.uncons with ended | ⟨record,rest,middle,action,equal,actual,projection,suffix⟩
 · exact ⟨ended.1,ended.2.symm⟩
 · have lookup : store.funcs[16]?=some (.funcNative RepairedInitialization.inst (.tf [.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body) := by
    rw [funcs];exact CollectorArgumentEmbedding.allocated_collect
   obtain ⟨rfl,middleEq⟩ := ApplicationCallPhases.native_step b store caller world 16
    RepairedInitialization.inst [.i32,.i32] [.i32] [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body
    [mark,result] [] lookup rfl action middle actual
   have middleCode : middle=⟨store,caller,CollectorArgumentEmbedding.childCode mark result,world⟩ := by
    simpa [CollectorArgumentEmbedding.childCode,CollectorArgumentEmbedding.childFrame,
     CollectorArgumentEmbedding.childBody] using middleEq
   subst middle
   have fixed : ReachableNativeWriters.nativeInstances store.funcs RepairedInitialization.inst=true := by
    rw [funcs];exact ReachableNativeWriters.allocated_instances
   have frames : CallFrameInstances.codeFrames RepairedInitialization.inst
    (CollectorArgumentEmbedding.childCode mark result) := by
    have original : CallFrameInstances.codeFrames RepairedInitialization.inst
     (CollectorReadHistory.invokeCode mark result) := by
     simp [CollectorReadHistory.invokeCode,CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames]
    exact (CallFrameInstances.browser_step_frames b .internal _ _ actual
     RepairedInitialization.inst fixed instanceEq original).2
   have invariants : ∀ acts cfg, BrowserRun b acts
    ⟨store,caller,CollectorArgumentEmbedding.childCode mark result,world⟩ cfg →
    cfg.frame.inst=RepairedInitialization.inst ∧
    CallFrameInstances.codeFrames RepairedInitialization.inst cfg.code ∧
    cfg.store.tables=RepairedInitialization.allocated.tables := by
    intro acts cfg path
    have safe := CallFrameInstances.browser_run_frames b acts _ cfg path
     RepairedInitialization.inst fixed instanceEq frames
    exact ⟨safe.1,safe.2,(StoreTableFrames.browser_run_tables b acts _ cfg path).trans tables⟩
   have free : CollectCallScopes.codeFree current.code := CollectCallScopes.browser_run_free b
    (rest.map StepRecord.action) _ current suffix.to_browser_run invariants
    (by simp [CollectCallScopes.codeFree,CollectCallScopes.instructionFree])
   exact False.elim (CollectInvokeOwners.direct_nonfree direct free)
end SectorLisp.WasmBridge.CollectorInvokeStop
#print axioms SectorLisp.WasmBridge.CollectorInvokeStop.terminal
