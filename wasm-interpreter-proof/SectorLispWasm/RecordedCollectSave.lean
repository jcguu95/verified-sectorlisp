import SectorLispWasm.ApplicationRecordedSave
import SectorLispWasm.CollectInvokeOwners
namespace SectorLisp.WasmBridge.RecordedCollectSave
open Wasm JournalFrameOrigins

/-- The same innermost owned collect slice uses the stronger origin in its
actual source, retaining every projected scope step in chronological parent order. -/
theorem owned_caller_trace (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records root parent)
 {outer outerAfter : Frame} {whole final : List AdministrativeInstruction}
 (owned : CollectInvokeOwners.OwnedInvoke16 b records RepairedInitialization.allocated.funcs
  parent.store parent.world outer whole outerAfter final)
 (tracked : JournalScopeHistory.codeOrigins b records RepairedInitialization.allocated.funcs
  parent.store parent.world whole) :
 ∃ arity frame code after next callerRecord initialStore initialFrame start trace,
 callerRecord∈records ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity initialStore initialFrame start ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 (callerRecord::trace).Sublist records ∧
 JournalScopeHistory.ProjectedRun b trace ⟨initialStore,initialFrame,start,callerRecord.before.world⟩
  ⟨parent.store,frame,code,parent.world⟩ ∧
 CoreSlice outer whole outerAfter final frame code after next ∧
 CollectInvokeOwners.DirectInvoke16 frame code after next := by
 revert tracked
 induction owned with
 | @scope arity frame after caller code next origin direct =>
  intro tracked
  obtain ⟨callerRecord,address,initialStore,initialFrame,start,trace,member,entry,located,chronology,path⟩ := tracked.1.1
  have equal := CollectCallerBridge.scope_caller b root rootFuncs rootTables rootFrame rootCode records parent journal
   callerRecord member address arity initialStore initialFrame start entry located
   (trace.map StepRecord.action) _ path.to_browser_run (CollectInvokeOwners.direct_nonfree direct)
  subst address
  exact ⟨arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,
   member,entry,located,chronology,path,.local,direct⟩
 | @context currentFrame currentAfter depth hole innerCode wholeCode innerNext finalCode filled refilled inner ih =>
  intro tracked
  have source := JournalScopeHistory.slice_source_origins b records RepairedInitialization.allocated.funcs
   parent.store parent.world (CoreSlice.label (frame:=currentFrame) (after:=currentAfter) filled refilled) tracked
  obtain ⟨arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,
   member,entry,located,chronology,path,slice,direct⟩ := ih source
  exact ⟨arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,
   member,entry,located,chronology,path,.trans (.label filled refilled) slice,direct⟩
 | child inner ih =>
  intro tracked
  obtain ⟨arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,
   member,entry,located,chronology,path,slice,direct⟩ := ih tracked.1.2
  exact ⟨arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,
   member,entry,located,chronology,path,.trans .local slice,direct⟩

private theorem values_shape (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : ActiveStackShape.codeShape code) : ActiveStackShape.codeShape (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem values_origins (b : HostBindings) (table : List FunctionClosure) (store : StoreRecord) (world : HostWorld)
 (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : JournalScopeHistory.codeOrigins b [] table store world code) :
 JournalScopeHistory.codeOrigins b [] table store world (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem values_frames (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : CallFrameInstances.codeFrames RepairedInitialization.inst code) :
 CallFrameInstances.codeFrames RepairedInitialization.inst (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨trivial,ih⟩

/-- Every specified observed collect16 record in the original actual initialized
call journal has its SAME caller20 entry and real local3 save record strictly
before that collector. The save is embedded in its actual parent Core step;
projected prefix/suffix retain the exact store/world, with no numeric, future
success or global-presence hypothesis. -/
theorem journal_observed_save (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ pre post arity frame code after next callerRecord initialStore initialFrame start trace
  value before savedRecord rest,
 records=pre++collectorRecord::post ∧
 JournalRun b pre ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ collectorRecord.before ∧
 BrowserStep b collectorRecord.action collectorRecord.before collectorRecord.after ∧
 JournalRun b post collectorRecord.after parent ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity initialStore initialFrame start ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 (callerRecord::trace).Sublist pre ∧
 [callerRecord,savedRecord,collectorRecord].Sublist records ∧ savedRecord∈pre ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 sglobVal initialStore initialFrame.inst 1=some value ∧ trace=before++savedRecord::rest ∧ before.length=4 ∧
 JournalScopeHistory.ProjectedRun b (before++[savedRecord])
  ⟨initialStore,initialFrame,start,callerRecord.before.world⟩
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world value) ∧
 JournalScopeHistory.ProjectedRun b rest
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world value)
  ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 value) [.basic (.const value),.basic (.setLocal 3)] [] ∧
 frame.locs[3]?=some value ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  frame code after next ∧ CollectInvokeOwners.DirectInvoke16 frame code after next := by
 obtain ⟨pre,post,split,front,actual,back⟩ := split_member b records _ parent journal collectorRecord member
 have owned := CollectInvokeOwners.initial_observed_owned b store caller world index args funcs tables callerInst other
  pre collectorRecord front collectorArity entryStore created body located
 have tracked := JournalScopeHistory.journal_run_origins b pre _ collectorRecord.before front
  RepairedInitialization.allocated.funcs funcs
  (values_shape args _ (by simp [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst]))
  (values_origins b RepairedInitialization.allocated.funcs store world args _
   (by simp [JournalScopeHistory.codeOrigins,JournalScopeHistory.instructionOrigins]))
 obtain ⟨arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,
  _,entry,entryLocated,chronology,path,slice,direct⟩ :=
  owned_caller_trace b _ funcs tables callerInst
   (values_frames args _ (by simp [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames]))
   pre collectorRecord.before front owned tracked
 obtain ⟨value,before,savedRecord,rest,traceEqual,count,found,savePrefix,saveSuffix,embedded,slot⟩ :=
  ApplicationRecordedSave.entry_projected_save b initialStore arity initialFrame start callerRecord.before.world
   entry trace ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ after next path direct
 have inTrace : savedRecord∈trace := by simp [traceEqual]
 have inPre : savedRecord∈pre := chronology.subset (by simp [inTrace])
 have pair : [callerRecord,savedRecord].Sublist pre :=
  ((List.singleton_sublist.mpr inTrace).cons_cons callerRecord).trans chronology
 have order : [callerRecord,savedRecord,collectorRecord].Sublist records := by
  rw [split]
  have ordered := pair.append_right [collectorRecord]
  simpa [List.append_assoc] using List.sublist_append_of_sublist_left (l₂:=post) ordered
 obtain ⟨_,_,_,_,saveActual,_⟩ := split_member b pre _ collectorRecord.before front savedRecord inPre
 exact ⟨pre,post,arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,value,before,savedRecord,rest,
  split,front,actual,back,entry,entryLocated,chronology,order,inPre,saveActual,found,traceEqual,count,
  savePrefix,saveSuffix,embedded,slot,slice,direct⟩

/-- Actual allocated export selection derives the enclosing noncollect index
restriction, while retaining the SAME arbitrary-seed journal and saved record. -/
theorem exported_journal_observed_save (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (item : ModuleExport) (exportMember : item∈RepairedInitialization.exports)
 (selected : item.desc=.func (.funcidx index))
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ pre post arity frame code after next callerRecord initialStore initialFrame start trace
  value before savedRecord rest,
 records=pre++collectorRecord::post ∧
 JournalRun b pre ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ collectorRecord.before ∧
 BrowserStep b collectorRecord.action collectorRecord.before collectorRecord.after ∧
 JournalRun b post collectorRecord.after parent ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity initialStore initialFrame start ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 (callerRecord::trace).Sublist pre ∧
 [callerRecord,savedRecord,collectorRecord].Sublist records ∧ savedRecord∈pre ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 sglobVal initialStore initialFrame.inst 1=some value ∧ trace=before++savedRecord::rest ∧ before.length=4 ∧
 JournalScopeHistory.ProjectedRun b (before++[savedRecord])
  ⟨initialStore,initialFrame,start,callerRecord.before.world⟩
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world value) ∧
 JournalScopeHistory.ProjectedRun b rest
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world value)
  ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 value) [.basic (.const value),.basic (.setLocal 3)] [] ∧
 frame.locs[3]?=some value ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  frame code after next ∧ CollectInvokeOwners.DirectInvoke16 frame code after next := by
 exact journal_observed_save b store caller world index args funcs tables callerInst
  (CollectCallerBridge.export_index_ne item exportMember index selected) records parent journal
  collectorRecord member collectorArity entryStore created body located

end SectorLisp.WasmBridge.RecordedCollectSave
#print axioms SectorLisp.WasmBridge.RecordedCollectSave.owned_caller_trace
#print axioms SectorLisp.WasmBridge.RecordedCollectSave.journal_observed_save

#print axioms SectorLisp.WasmBridge.RecordedCollectSave.exported_journal_observed_save
