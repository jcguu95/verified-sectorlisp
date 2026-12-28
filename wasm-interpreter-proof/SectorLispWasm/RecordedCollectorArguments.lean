import SectorLispWasm.ApplicationCollectorArguments
import SectorLispWasm.SavedApplicationPrefix
import SectorLispWasm.RecordedCollectSave
namespace SectorLisp.WasmBridge.RecordedCollectorArguments
open Wasm JournalFrameOrigins
private def tail := toEList ([Wasm.BasicInstruction.setLocal 5]++RepairedReader.applicationCollectCall)

/-- For every specified observed collector16 in the SAME original initialized
call journal, its two actual arguments are the M4 saved mark and the actual
Apply child result. The completion, write5 and both reads/direct call retain
chronological original parent records and their exact projections. -/
theorem journal_arguments (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List StepRecord) (parent : BrowserConfig)
 (journal : JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (collectorRecord : StepRecord) (member : collectorRecord∈records)
 (collectorArity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : EntryObserved collectorRecord 16 collectorArity entryStore created body) :
 ∃ callerRecord savedRecord exitRecord writeRecord read3Record read5Record callRecord
  savedValue result applyFrame out endWorld childEnd bodyEnd arity initialStore initialFrame start applyStore applyWorld before,
 [callerRecord,savedRecord,exitRecord,writeRecord,read3Record,read5Record,callRecord,collectorRecord].Sublist records ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 sglobVal initialStore initialFrame.inst 1=some savedValue ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 savedValue) [.basic (.const savedValue),.basic (.setLocal 3)] [] ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 BrowserStep b exitRecord.action exitRecord.before exitRecord.after ∧
 BrowserStep b writeRecord.action writeRecord.before writeRecord.after ∧
 BrowserStep b read3Record.action read3Record.before read3Record.after ∧
 BrowserStep b read5Record.action read5Record.before read5Record.after ∧
 BrowserStep b callRecord.action callRecord.before callRecord.after ∧
 Embedding collectorRecord out out endWorld (setLocalFrame applyFrame 5 result) (setLocalFrame applyFrame 5 result)
  (vToEList [savedValue,result]++[.invoke 16])
  [.local 1 (CollectorArgumentEmbedding.childFrame savedValue result) CollectorArgumentEmbedding.childBody] ∧
 (setLocalFrame applyFrame 5 result).locs[3]?=some savedValue ∧
 (setLocalFrame applyFrame 5 result).locs[5]?=some result ∧
 JournalScopeHistory.ProjectedRun b before ⟨applyStore,applyFrame,ApplicationApplyHistory.initialCode,applyWorld⟩
  ⟨out,applyFrame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection exitRecord .internal
  ⟨out,applyFrame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,applyFrame,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,applyFrame,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read3Code,endWorld⟩ ∧
 JournalScopeHistory.Projection read3Record .internal
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read3Code,endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read5Code savedValue,endWorld⟩ ∧
 JournalScopeHistory.Projection read5Record .internal
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read5Code savedValue,endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.callCode savedValue result,endWorld⟩ ∧
 JournalScopeHistory.Projection callRecord .internal
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.callCode savedValue result,endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.invokeCode savedValue result,endWorld⟩ := by
 obtain ⟨pre,post,arity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,trace,savedValue,beforeSave,savedRecord,remaining,
  split,front,collectorActual,_,entry,callerLocated,chronology,_,_,saveActual,globalFound,traceEq,_,_,savedSuffix,saveEmbedded,savedSlot,slice,direct⟩ :=
  RecordedCollectSave.journal_observed_save b store caller world index args funcs tables callerInst other records parent journal
   collectorRecord member collectorArity entryStore created body located
 have initialFuncs : initialStore.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 obtain ⟨initialInst,_,_,_⟩ := ApplicationMarkOrigins.entry_shape initialStore arity initialFrame start entry
 have callerMember : callerRecord∈pre := chronology.subset (by simp)
 obtain ⟨_,_,_,callerPrefix,_,_⟩ := split_member b pre _ collectorRecord.before front callerRecord callerMember
 have initialStoreEq : callerRecord.before.store=initialStore := by
  obtain ⟨_,_,embedded⟩ := callerLocated
  exact embedded.2.1
 have initialTables : initialStore.tables=RepairedInitialization.allocated.tables := by
  rw [←initialStoreEq]
  exact (StoreTableFrames.browser_run_tables b _ _ _ (to_browser_run b _ _ _ callerPrefix)).trans tables
 obtain ⟨savedPrefix,applyRecords,applyStore,evlisValue,applyWorld,remainingEq,_,applySuffix,applyFuncs,applyTables⟩ :=
  SavedApplicationPrefix.saved_apply b initialStore initialFrame callerRecord.before.world savedValue initialFuncs initialTables initialInst
   remaining ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ after next savedSuffix direct
 let applyFrame := setLocalFrame (setLocalFrame initialFrame 3 savedValue) 4 evlisValue
 have applyInst : applyFrame.inst=RepairedInitialization.inst := initialInst
 obtain ⟨before,exitRecord,writeRecord,read3Record,read5Record,callRecord,out,childEnd,bodyEnd,endWorld,result,
  applyEq,currentEq,resultSlot,applyBefore,_,exitProjection,writeProjection,read3Projection,read5Projection,callProjection⟩ :=
  ApplicationCollectorArguments.projected_arguments b applyStore applyFrame applyWorld applyFuncs applyTables applyInst
   applyRecords ⟨collectorRecord.before.store,frame,code,collectorRecord.before.world⟩ after next savedValue applySuffix direct savedSlot
 have selected : [exitRecord,writeRecord,read3Record,read5Record,callRecord].Sublist remaining := by
  rw [remainingEq,applyEq]
  exact List.sublist_append_of_sublist_right (List.sublist_append_of_sublist_right (List.Sublist.refl _))
 have selectedTrace : [savedRecord,exitRecord,writeRecord,read3Record,read5Record,callRecord].Sublist trace := by
  rw [traceEq]
  exact List.sublist_append_of_sublist_right (selected.cons_cons savedRecord)
 have ordered : [callerRecord,savedRecord,exitRecord,writeRecord,read3Record,read5Record,callRecord].Sublist pre :=
  (selectedTrace.cons_cons callerRecord).trans chronology
 have order : [callerRecord,savedRecord,exitRecord,writeRecord,read3Record,read5Record,callRecord,collectorRecord].Sublist records := by
  rw [split]
  have all := ordered.append_right [collectorRecord]
  simpa [List.append_assoc] using List.sublist_append_of_sublist_left (l₂:=post) all
 obtain ⟨_,_,_,_,exitActual,_⟩ := split_member b pre _ collectorRecord.before front exitRecord (ordered.subset (by simp))
 obtain ⟨_,_,_,_,writeActual,_⟩ := split_member b pre _ collectorRecord.before front writeRecord (ordered.subset (by simp))
 obtain ⟨_,_,_,_,read3Actual,_⟩ := split_member b pre _ collectorRecord.before front read3Record (ordered.subset (by simp))
 obtain ⟨_,_,_,_,read5Actual,_⟩ := split_member b pre _ collectorRecord.before front read5Record (ordered.subset (by simp))
 obtain ⟨_,_,_,_,callActual,_⟩ := split_member b pre _ collectorRecord.before front callRecord (ordered.subset (by simp))
 have currentStore : collectorRecord.before.store=out := congrArg BrowserConfig.store currentEq
 have currentFrame : frame=setLocalFrame applyFrame 5 result := congrArg BrowserConfig.frame currentEq
 have currentCode : code=CollectorReadHistory.invokeCode savedValue result := congrArg BrowserConfig.code currentEq
 have currentWorld : collectorRecord.before.world=endWorld := congrArg BrowserConfig.world currentEq
 have outFuncs : out.funcs=RepairedInitialization.allocated.funcs := by
  rw [←currentStore]
  exact (StoreFunctionFrames.browser_run_funcs b _ _ _ (to_browser_run b _ _ _ front)).trans funcs
 have embedded := CollectorArgumentEmbedding.argument_embedding b collectorRecord frame after next savedValue result
  (by rw [currentStore];exact outFuncs) (by simpa only [currentCode] using slice) collectorActual
 have markSlot : (setLocalFrame applyFrame 5 result).locs[3]?=some savedValue := by
  simpa only [currentFrame] using savedSlot
 exact ⟨callerRecord,savedRecord,exitRecord,writeRecord,read3Record,read5Record,callRecord,savedValue,result,applyFrame,out,endWorld,childEnd,bodyEnd,arity,initialStore,initialFrame,start,applyStore,applyWorld,before,
  order,callerLocated,globalFound,saveEmbedded,saveActual,exitActual,writeActual,read3Actual,read5Actual,callActual,
  by simpa only [currentStore,currentFrame,currentWorld] using embedded,markSlot,resultSlot,
  applyBefore,exitProjection,writeProjection,read3Projection,read5Projection,callProjection⟩
/-- The export variant derives the initial-index restriction from its actual descriptor. -/
theorem exported_journal_arguments (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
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
 ∃ callerRecord savedRecord exitRecord writeRecord read3Record read5Record callRecord
  savedValue result applyFrame out endWorld childEnd bodyEnd arity initialStore initialFrame start applyStore applyWorld before,
 [callerRecord,savedRecord,exitRecord,writeRecord,read3Record,read5Record,callRecord,collectorRecord].Sublist records ∧
 EntryObserved callerRecord 20 arity initialStore initialFrame start ∧
 sglobVal initialStore initialFrame.inst 1=some savedValue ∧
 Embedding savedRecord initialStore initialStore (hitWorld callerRecord.before.world 4)
  initialFrame (setLocalFrame initialFrame 3 savedValue) [.basic (.const savedValue),.basic (.setLocal 3)] [] ∧
 BrowserStep b savedRecord.action savedRecord.before savedRecord.after ∧
 BrowserStep b exitRecord.action exitRecord.before exitRecord.after ∧
 BrowserStep b writeRecord.action writeRecord.before writeRecord.after ∧
 BrowserStep b read3Record.action read3Record.before read3Record.after ∧
 BrowserStep b read5Record.action read5Record.before read5Record.after ∧
 BrowserStep b callRecord.action callRecord.before callRecord.after ∧
 Embedding collectorRecord out out endWorld (setLocalFrame applyFrame 5 result) (setLocalFrame applyFrame 5 result)
  (vToEList [savedValue,result]++[.invoke 16])
  [.local 1 (CollectorArgumentEmbedding.childFrame savedValue result) CollectorArgumentEmbedding.childBody] ∧
 (setLocalFrame applyFrame 5 result).locs[3]?=some savedValue ∧
 (setLocalFrame applyFrame 5 result).locs[5]?=some result ∧
 JournalScopeHistory.ProjectedRun b before ⟨applyStore,applyFrame,ApplicationApplyHistory.initialCode,applyWorld⟩
  ⟨out,applyFrame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection exitRecord .internal
  ⟨out,applyFrame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,applyFrame,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,applyFrame,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read3Code,endWorld⟩ ∧
 JournalScopeHistory.Projection read3Record .internal
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read3Code,endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read5Code savedValue,endWorld⟩ ∧
 JournalScopeHistory.Projection read5Record .internal
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.read5Code savedValue,endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.callCode savedValue result,endWorld⟩ ∧
 JournalScopeHistory.Projection callRecord .internal
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.callCode savedValue result,endWorld⟩
  ⟨out,setLocalFrame applyFrame 5 result,CollectorReadHistory.invokeCode savedValue result,endWorld⟩ := by
 exact journal_arguments b store caller world index args funcs tables callerInst
  (CollectCallerBridge.export_index_ne item exportMember index selected) records parent journal collectorRecord member
  collectorArity entryStore created body located
end SectorLisp.WasmBridge.RecordedCollectorArguments
#print axioms SectorLisp.WasmBridge.RecordedCollectorArguments.journal_arguments
#print axioms SectorLisp.WasmBridge.RecordedCollectorArguments.exported_journal_arguments
