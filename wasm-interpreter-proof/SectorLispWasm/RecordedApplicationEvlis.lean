import SectorLispWasm.ApplicationEvlisHistory
import SectorLispWasm.RecordedCollectSave
namespace SectorLisp.WasmBridge.RecordedApplicationEvlis
open Wasm JournalFrameOrigins

/-- Every specified observed collect16 has the SAME prior caller20, save and
Evlis17 entry records in its original actual initialized-call journal. The real
post-save Evlis prefix and remaining scope run are retained; arbitrary seed and
both growth outcomes remain. Whole M5 still requires the later child/Apply reads. -/
theorem journal_evlis_entry (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ arity callerRecord savedRecord evlisRecord initialStore initialFrame start value value1 value2
  beforeEvlis rest frame code after next,
 [callerRecord,savedRecord,evlisRecord,collectorRecord].Sublist records ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 EntryObserved evlisRecord 17 1 initialStore (ApplicationEvlisHistory.childFrame value1 value2) ApplicationEvlisHistory.childBody ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 BrowserStep b evlisRecord.action evlisRecord.before evlisRecord.after ∧
 beforeEvlis.length=3 ∧
 JournalScopeHistory.ProjectedRun b (beforeEvlis++[evlisRecord])
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world value)
  ⟨initialStore,setLocalFrame initialFrame 3 value,ApplicationEvlisHistory.childCode value1 value2,hitWorld callerRecord.before.world 4⟩ ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨initialStore,setLocalFrame initialFrame 3 value,ApplicationEvlisHistory.childCode value1 value2,hitWorld callerRecord.before.world 4⟩
  ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 value) [.basic (.const value),.basic (.setLocal 3)] [] ∧
 frame.locs[3]?=some value ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  frame code after next ∧ CollectInvokeOwners.DirectInvoke16 frame code after next := by
 obtain ⟨pre,post,arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,value,before,savedRecord,rest,
  split,front,_,_,entry,callerLocated,chronology,_,_,saveActual,_,traceEq,_,_,savedSuffix,saveEmbedded,slot,slice,direct⟩ :=
  RecordedCollectSave.journal_observed_save b store caller world index args funcs tables callerInst other records parent journal
   collectorRecord member collectorArity entryStore created body located
 have initialFuncs : initialStore.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 obtain ⟨initialInst,_,_,_⟩ := ApplicationMarkOrigins.entry_shape initialStore arity initialFrame start entry
 obtain ⟨value1,value2,first,second,third,evlisRecord,suffix,restEq,evlisEntry,evlisPrefix,evlisSuffix⟩ :=
  ApplicationEvlisHistory.saved_evlis_prefix b initialStore initialFrame callerRecord.before.world value initialFuncs initialInst
   rest ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ after next savedSuffix direct
 have memberRest : evlisRecord∈rest := by simp [restEq]
 have pair : [savedRecord,evlisRecord].Sublist (savedRecord::rest) :=
  (List.singleton_sublist.mpr memberRest).cons_cons savedRecord
 have pairTrace : [savedRecord,evlisRecord].Sublist trace := by
  rw [traceEq]
  exact List.sublist_append_of_sublist_right pair
 have triple : [callerRecord,savedRecord,evlisRecord].Sublist pre :=
  (pairTrace.cons_cons callerRecord).trans chronology
 have order : [callerRecord,savedRecord,evlisRecord,collectorRecord].Sublist records := by
  rw [split]
  have ordered := triple.append_right [collectorRecord]
  simpa [List.append_assoc] using List.sublist_append_of_sublist_left (l₂:=post) ordered
 have evlisInPre : evlisRecord∈pre := chronology.subset (by simp [traceEq,memberRest])
 obtain ⟨_,_,_,_,evlisActual,_⟩ := split_member b pre _ collectorRecord.before front evlisRecord evlisInPre
 exact ⟨arity,callerRecord,savedRecord,evlisRecord,initialStore,initialFrame,start,value,value1,value2,
  [first,second,third],suffix,frame,code,after,next,order,callerLocated,evlisEntry,saveActual,evlisActual,rfl,
  evlisPrefix,evlisSuffix,saveEmbedded,slot,slice,direct⟩

/-- Derive the enclosing initial-index restriction from the actual allocated
function export descriptor while keeping the same original journal and records. -/
theorem exported_journal_evlis_entry (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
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
 ∃ arity callerRecord savedRecord evlisRecord initialStore initialFrame start value value1 value2
  beforeEvlis rest frame code after next,
 [callerRecord,savedRecord,evlisRecord,collectorRecord].Sublist records ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 EntryObserved evlisRecord 17 1 initialStore (ApplicationEvlisHistory.childFrame value1 value2) ApplicationEvlisHistory.childBody ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 BrowserStep b evlisRecord.action evlisRecord.before evlisRecord.after ∧
 beforeEvlis.length=3 ∧
 JournalScopeHistory.ProjectedRun b (beforeEvlis++[evlisRecord])
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world value)
  ⟨initialStore,setLocalFrame initialFrame 3 value,ApplicationEvlisHistory.childCode value1 value2,hitWorld callerRecord.before.world 4⟩ ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨initialStore,setLocalFrame initialFrame 3 value,ApplicationEvlisHistory.childCode value1 value2,hitWorld callerRecord.before.world 4⟩
  ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 value) [.basic (.const value),.basic (.setLocal 3)] [] ∧
 frame.locs[3]?=some value ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  frame code after next ∧ CollectInvokeOwners.DirectInvoke16 frame code after next := by
 exact journal_evlis_entry b store caller world index args funcs tables callerInst
  (CollectCallerBridge.export_index_ne item exportMember index selected) records parent journal collectorRecord member
  collectorArity entryStore created body located
end SectorLisp.WasmBridge.RecordedApplicationEvlis
#print axioms SectorLisp.WasmBridge.RecordedApplicationEvlis.journal_evlis_entry
#print axioms SectorLisp.WasmBridge.RecordedApplicationEvlis.exported_journal_evlis_entry
