import SectorLispWasm.ApplicationAnyPrefix
import SectorLispWasm.ActiveLocalOrigins
import SectorLispWasm.RecordedCollectSave
namespace SectorLisp.WasmBridge.RecordedActiveMarks
open Wasm JournalFrameOrigins

/-- A child20 has either not saved its mark yet, or its actual current mark is
located after the outer save and its own entry in the original parent journal. -/
def ChildMark (b : HostBindings) (original : List StepRecord) (outerSave childEntry : StepRecord)
 (store : StoreRecord) (frame : Frame) (start : List AdministrativeInstruction) (trace : List StepRecord)
 (current : BrowserConfig) : Prop :=
 ApplicationAnyPrefix.PreSave store frame childEntry.before.world current ∨
 ∃ value before savedRecord rest,
 trace=before++savedRecord::rest ∧ before.length=4 ∧
 [outerSave,childEntry,savedRecord].Sublist original ∧ sglobVal store frame.inst 1=some value ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 JournalScopeHistory.ProjectedRun b (before++[savedRecord]) ⟨store,frame,start,childEntry.before.world⟩
  (ApplicationPreambleHistory.saved store frame childEntry.before.world value) ∧
 JournalScopeHistory.ProjectedRun b rest (ApplicationPreambleHistory.saved store frame childEntry.before.world value) current ∧
 Embedding savedRecord store store (hitWorld childEntry.before.world 4) frame (setLocalFrame frame 3 value)
  [.basic (.const value),.basic (.setLocal 3)] [] ∧ current.frame.locs[3]?=some value

/-- Classify a currently active child20 without assuming a future collector.
Its actual save, if reached, follows the outer save in the SAME original records. -/
theorem child_mark (b : HostBindings) (original records : List StepRecord) (root parent : BrowserConfig)
 (journal : JournalRun b original root parent) (outerSave childEntry : StepRecord)
 (store : StoreRecord) (arity : Nat) (frame : Frame) (start : List AdministrativeInstruction)
 (trace : List StepRecord) (current : BrowserConfig)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity store frame start)
 (path : JournalScopeHistory.ProjectedRun b trace ⟨store,frame,start,childEntry.before.world⟩ current)
 (childOrder : (childEntry::trace).Sublist records) (outerOrder : (outerSave::records).Sublist original) :
 ChildMark b original outerSave childEntry store frame start trace current := by
 rcases ApplicationAnyPrefix.entry_split b store arity frame start childEntry.before.world entry trace current path with early | saved
 · exact .inl early
 · obtain ⟨value,before,savedRecord,rest,split,length,found,scopePrefix,suffix,embedded,slot⟩ := saved
   have member : savedRecord∈trace := by simp [split]
   have ordered : [outerSave,childEntry,savedRecord].Sublist original :=
    ((((List.singleton_sublist.mpr member).cons_cons childEntry).trans childOrder).cons_cons outerSave).trans outerOrder
   have originalMember : savedRecord∈original := ordered.subset (by simp)
   obtain ⟨_,_,_,_,actual,_⟩ := split_member b original root parent journal savedRecord originalMember
   exact .inr ⟨value,before,savedRecord,rest,split,length,ordered,found,actual,scopePrefix,suffix,embedded,slot⟩

/-- At EVERY specified prefix of the real saved suffix before an observed
outer collector, all active descendants have entries/traces after the outer
save in the SAME original journal. Active application20 descendants additionally
have either an unsaved preamble or an ordered actual save with their current
mark preserved. Child returns, arbitrary Core/hosts and both growth outcomes
are included; no future child success or numerical seed bound is assumed. -/
theorem journal_active (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ callerRecord savedRecord initialStore initialFrame savedValue remaining scope after next,
 [callerRecord,savedRecord,collectorRecord].Sublist records ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 sglobVal initialStore initialFrame.inst 1=some savedValue ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 savedValue) [.basic (.const savedValue),.basic (.setLocal 3)] [] ∧
 scope.store=collectorRecord.before.store ∧ scope.world=collectorRecord.before.world ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  scope.frame scope.code after next ∧ CollectInvokeOwners.DirectInvoke16 scope.frame scope.code after next ∧
 JournalScopeHistory.ProjectedRun b remaining
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world savedValue) scope ∧
 ∀ left right, remaining=left++right → ∃ middle,
 JournalScopeHistory.ProjectedRun b left
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world savedValue) middle ∧
 JournalScopeHistory.ProjectedRun b right middle scope ∧ middle.frame.locs[3]?=some savedValue ∧
 ∀ arity child code, ActiveLocalOrigins.LocalAt middle.frame middle.code arity child code →
 ∃ childEntry address childStore childFrame start trace,
 [callerRecord,savedRecord,childEntry,collectorRecord].Sublist records ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity childStore childFrame start ∧
 EntryObserved childEntry address arity childStore childFrame start ∧
 BrowserStep b childEntry.action childEntry.before childEntry.after ∧
 (childEntry::trace).Sublist left ∧
 JournalScopeHistory.ProjectedRun b trace ⟨childStore,childFrame,start,childEntry.before.world⟩
  ⟨middle.store,child,code,middle.world⟩ ∧
 (address=20 → ChildMark b records savedRecord childEntry childStore childFrame start trace
  ⟨middle.store,child,code,middle.world⟩) := by
 obtain ⟨pre,post,arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,savedValue,beforeSave,savedRecord,remaining,
  split,front,_,_,entry,callerLocated,chronology,order,_,saveActual,found,traceEq,_,_,savedSuffix,saveEmbedded,_,collectorSlice,collectorDirect⟩ :=
  RecordedCollectSave.journal_observed_save b store caller world index args funcs tables callerInst other records parent journal
   collectorRecord member collectorArity entryStore created body located
 have initialFuncs : initialStore.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 obtain ⟨initialInst,initialLength,_,_⟩ := ApplicationMarkOrigins.entry_shape initialStore arity initialFrame start entry
 refine ⟨callerRecord,savedRecord,initialStore,initialFrame,savedValue,remaining,⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩,after,next,order,saveActual,found,saveEmbedded,rfl,rfl,collectorSlice,collectorDirect,savedSuffix,?_⟩
 intro left right remainingEq
 obtain ⟨middle,scopePrefix,suffix⟩ := ActiveLocalOrigins.split_records savedSuffix left right remainingEq
 have markSlot := NativeLocalSlots.application_tail_slot b initialStore (setLocalFrame initialFrame 3 savedValue)
  (hitWorld callerRecord.before.world 4) savedValue
  (ApplicationMarkSave.saved_slot initialFrame savedValue (by rw [initialLength];decide))
  (left.map StepRecord.action) middle scopePrefix.to_browser_run
 refine ⟨middle,scopePrefix,suffix,markSlot,?_⟩
 intro childArity child childCode active
 have tracked := ActiveLocalOrigins.saved_origins b initialStore initialFrame callerRecord.before.world savedValue left middle scopePrefix
 rw [initialFuncs] at tracked
 obtain ⟨childEntry,address,childStore,childFrame,childStart,childTrace,childMember,childNative,childLocated,childOrder,childPath⟩ :=
  active.origin b left RepairedInitialization.allocated.funcs middle.store middle.world tracked
 have savedOrder : (callerRecord::savedRecord::remaining).Sublist pre := by
  have savedTrace : (savedRecord::remaining).Sublist trace := by
   rw [traceEq];exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
  exact (savedTrace.cons_cons callerRecord).trans chronology
 have leftPrefix : left.Sublist remaining := by
  rw [remainingEq];exact List.sublist_append_of_sublist_left (List.Sublist.refl _)
 have partialOrder : (callerRecord::savedRecord::left).Sublist pre :=
  ((leftPrefix.cons_cons savedRecord).cons_cons callerRecord).trans savedOrder
 have selected : [callerRecord,savedRecord,childEntry].Sublist pre :=
  (((List.singleton_sublist.mpr childMember).cons_cons savedRecord).cons_cons callerRecord).trans partialOrder
 have originalOrder : [callerRecord,savedRecord,childEntry,collectorRecord].Sublist records := by
  rw [split]
  have extended := selected.append_right [collectorRecord]
  simpa [List.append_assoc] using List.sublist_append_of_sublist_left (l₂:=post) extended
 have outerOrder : (savedRecord::left).Sublist records := by
  have skip : (savedRecord::left).Sublist (callerRecord::savedRecord::left) :=
   List.sublist_append_of_sublist_right (l₁:=[callerRecord]) (List.Sublist.refl _)
  rw [split]
  exact List.sublist_append_of_sublist_left ((skip.trans partialOrder))
 obtain ⟨_,_,_,_,childActual,_⟩ := split_member b records _ parent journal childEntry (originalOrder.subset (by simp))
 refine ⟨childEntry,address,childStore,childFrame,childStart,childTrace,originalOrder,childNative,childLocated,childActual,
  childOrder,childPath,?_⟩
 intro addressEq
 subst address
 exact child_mark b records left _ parent journal savedRecord childEntry childStore childArity childFrame childStart
  childTrace _ childNative childPath childOrder outerOrder
/-- The actual export descriptor supplies the initial index restriction. -/
theorem exported_journal_active (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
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
 ∃ callerRecord savedRecord initialStore initialFrame savedValue remaining scope after next,
 [callerRecord,savedRecord,collectorRecord].Sublist records ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 sglobVal initialStore initialFrame.inst 1=some savedValue ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 savedValue) [.basic (.const savedValue),.basic (.setLocal 3)] [] ∧
 scope.store=collectorRecord.before.store ∧ scope.world=collectorRecord.before.world ∧
 CoreSlice collectorRecord.before.frame collectorRecord.before.code collectorRecord.after.frame collectorRecord.after.code
  scope.frame scope.code after next ∧ CollectInvokeOwners.DirectInvoke16 scope.frame scope.code after next ∧
 JournalScopeHistory.ProjectedRun b remaining
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world savedValue) scope ∧
 ∀ left right, remaining=left++right → ∃ middle,
 JournalScopeHistory.ProjectedRun b left
  (ApplicationPreambleHistory.saved initialStore initialFrame callerRecord.before.world savedValue) middle ∧
 JournalScopeHistory.ProjectedRun b right middle scope ∧ middle.frame.locs[3]?=some savedValue ∧
 ∀ arity child code, ActiveLocalOrigins.LocalAt middle.frame middle.code arity child code →
 ∃ childEntry address childStore childFrame start trace,
 [callerRecord,savedRecord,childEntry,collectorRecord].Sublist records ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity childStore childFrame start ∧
 EntryObserved childEntry address arity childStore childFrame start ∧
 BrowserStep b childEntry.action childEntry.before childEntry.after ∧
 (childEntry::trace).Sublist left ∧
 JournalScopeHistory.ProjectedRun b trace ⟨childStore,childFrame,start,childEntry.before.world⟩
  ⟨middle.store,child,code,middle.world⟩ ∧
 (address=20 → ChildMark b records savedRecord childEntry childStore childFrame start trace
  ⟨middle.store,child,code,middle.world⟩) := by
 exact journal_active b store caller world index args funcs tables callerInst
  (CollectCallerBridge.export_index_ne item exportMember index selected) records parent journal collectorRecord member
  collectorArity entryStore created body located
end SectorLisp.WasmBridge.RecordedActiveMarks
#print axioms SectorLisp.WasmBridge.RecordedActiveMarks.child_mark
#print axioms SectorLisp.WasmBridge.RecordedActiveMarks.journal_active
#print axioms SectorLisp.WasmBridge.RecordedActiveMarks.exported_journal_active
