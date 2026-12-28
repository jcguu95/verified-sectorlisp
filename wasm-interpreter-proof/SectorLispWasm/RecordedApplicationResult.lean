import SectorLispWasm.ApplicationEvlisResult
import SectorLispWasm.RecordedCollectSave
namespace SectorLisp.WasmBridge.RecordedApplicationResult
open Wasm JournalFrameOrigins

/-- Every specified observed collect16 has its actual prior Evlis completion and
setLocal4 parent records in the SAME initialized-call journal. Actual Apply start,
result slot and remaining owned run are retained; no child-success/seed premise. -/
theorem journal_result (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ arity callerRecord savedRecord entryRecord exitRecord writeRecord initialStore initialFrame start savedValue
  out childEnd bodyEnd endWorld value value1 value2 before rest frame code after next,
 [callerRecord,savedRecord,entryRecord,exitRecord,writeRecord,collectorRecord].Sublist records ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 EntryObserved entryRecord 17 1 initialStore (ApplicationEvlisHistory.childFrame value1 value2) ApplicationEvlisHistory.childBody ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 BrowserStep b exitRecord.action exitRecord.before exitRecord.after ∧
 BrowserStep b writeRecord.action writeRecord.before writeRecord.after ∧
 JournalScopeHistory.ProjectedRun b before (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world savedValue)
  ⟨out,setLocalFrame initialFrame 3 savedValue,
   [.label 1 [] (.local 1 childEnd bodyEnd::toEList RepairedReader.applicationAfterEvlis)],endWorld⟩ ∧
 Embedding exitRecord out out endWorld (setLocalFrame initialFrame 3 savedValue) (setLocalFrame initialFrame 3 savedValue)
  [.local 1 childEnd bodyEnd] [.basic (.const value)] ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,setLocalFrame initialFrame 3 savedValue,
   [.label 1 [] (.basic (.const value)::toEList RepairedReader.applicationAfterEvlis)],endWorld⟩
  ⟨out,setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 value,ApplicationEvlisResult.applyCode,endWorld⟩ ∧
 (setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 value).locs[4]?=some value ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨out,setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 value,ApplicationEvlisResult.applyCode,endWorld⟩
  ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ ∧
 frame.locs[3]?=some savedValue ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  frame code after next ∧ CollectInvokeOwners.DirectInvoke16 frame code after next := by
 obtain ⟨pre,post,arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,savedValue,beforeSave,savedRecord,remaining,
  split,front,_,_,entry,callerLocated,chronology,_,_,saveActual,_,traceEq,_,_,savedSuffix,_,savedSlot,slice,direct⟩ :=
  RecordedCollectSave.journal_observed_save b store caller world index args funcs tables callerInst other records parent journal
   collectorRecord member collectorArity entryStore created body located
 have initialFuncs : initialStore.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 obtain ⟨initialInst,_,_,_⟩ := ApplicationMarkOrigins.entry_shape initialStore arity initialFrame start entry
 obtain ⟨before,entryRecord,exitRecord,writeRecord,rest,out,childEnd,bodyEnd,endWorld,value,value1,value2,
  remainingEq,entryBefore,evlisEntry,preamble,_,exitEmbedded,_,writeProjection,_,slot4,back⟩ :=
  ApplicationEvlisResult.saved_write4 b initialStore initialFrame callerRecord.before.world savedValue initialFuncs initialInst
   remaining ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ after next savedSuffix direct
 have selected : [entryRecord,exitRecord,writeRecord].Sublist remaining := by
  rw [remainingEq]
  have pair := (List.singleton_sublist.mpr entryBefore).append_right [exitRecord,writeRecord]
  simpa [List.append_assoc] using List.sublist_append_of_sublist_left (l₂:=rest) pair
 have selectedTrace : [savedRecord,entryRecord,exitRecord,writeRecord].Sublist trace := by
  rw [traceEq]
  exact List.sublist_append_of_sublist_right (selected.cons_cons savedRecord)
 have ordered : [callerRecord,savedRecord,entryRecord,exitRecord,writeRecord].Sublist pre :=
  (selectedTrace.cons_cons callerRecord).trans chronology
 have order : [callerRecord,savedRecord,entryRecord,exitRecord,writeRecord,collectorRecord].Sublist records := by
  rw [split]
  have all := ordered.append_right [collectorRecord]
  simpa [List.append_assoc] using List.sublist_append_of_sublist_left (l₂:=post) all
 have exitMember : exitRecord∈pre := ordered.subset (by simp)
 have writeMember : writeRecord∈pre := ordered.subset (by simp)
 obtain ⟨_,_,_,_,exitActual,_⟩ := split_member b pre _ collectorRecord.before front exitRecord exitMember
 obtain ⟨_,_,_,_,writeActual,_⟩ := split_member b pre _ collectorRecord.before front writeRecord writeMember
 exact ⟨arity,callerRecord,savedRecord,entryRecord,exitRecord,writeRecord,initialStore,initialFrame,start,savedValue,
  out,childEnd,bodyEnd,endWorld,value,value1,value2,before,rest,frame,code,after,next,
  order,callerLocated,evlisEntry,saveActual,exitActual,writeActual,preamble,exitEmbedded,writeProjection,slot4,back,savedSlot,slice,direct⟩

/-- Derive the initial-index restriction from the actual allocated export descriptor. -/
theorem exported_journal_result (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (item : ModuleExport) (exportMember : item∈RepairedInitialization.exports) (selected : item.desc=.func (.funcidx index))
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ arity callerRecord savedRecord entryRecord exitRecord writeRecord initialStore initialFrame start savedValue
  out childEnd bodyEnd endWorld value value1 value2 before rest frame code after next,
 [callerRecord,savedRecord,entryRecord,exitRecord,writeRecord,collectorRecord].Sublist records ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 EntryObserved entryRecord 17 1 initialStore (ApplicationEvlisHistory.childFrame value1 value2) ApplicationEvlisHistory.childBody ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 BrowserStep b exitRecord.action exitRecord.before exitRecord.after ∧
 BrowserStep b writeRecord.action writeRecord.before writeRecord.after ∧
 JournalScopeHistory.ProjectedRun b before (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world savedValue)
  ⟨out,setLocalFrame initialFrame 3 savedValue,
   [.label 1 [] (.local 1 childEnd bodyEnd::toEList RepairedReader.applicationAfterEvlis)],endWorld⟩ ∧
 Embedding exitRecord out out endWorld (setLocalFrame initialFrame 3 savedValue) (setLocalFrame initialFrame 3 savedValue)
  [.local 1 childEnd bodyEnd] [.basic (.const value)] ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,setLocalFrame initialFrame 3 savedValue,
   [.label 1 [] (.basic (.const value)::toEList RepairedReader.applicationAfterEvlis)],endWorld⟩
  ⟨out,setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 value,ApplicationEvlisResult.applyCode,endWorld⟩ ∧
 (setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 value).locs[4]?=some value ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨out,setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 value,ApplicationEvlisResult.applyCode,endWorld⟩
  ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ ∧
 frame.locs[3]?=some savedValue ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  frame code after next ∧ CollectInvokeOwners.DirectInvoke16 frame code after next := by
 exact journal_result b store caller world index args funcs tables callerInst
  (CollectCallerBridge.export_index_ne item exportMember index selected) records parent journal collectorRecord member
  collectorArity entryStore created body located
end SectorLisp.WasmBridge.RecordedApplicationResult
#print axioms SectorLisp.WasmBridge.RecordedApplicationResult.journal_result
#print axioms SectorLisp.WasmBridge.RecordedApplicationResult.exported_journal_result
