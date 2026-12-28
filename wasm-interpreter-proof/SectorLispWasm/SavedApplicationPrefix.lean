import SectorLispWasm.ApplicationEvlisResult
namespace SectorLisp.WasmBridge.SavedApplicationPrefix
open Wasm IrisWasm JournalFrameOrigins
private def tail := toEList RepairedReader.applicationAfterEvlis

/-- The M4 saved suffix supplies a complete actual prefix through Evlis return
and setLocal4 to the real Apply start. Exact original parent records and the
remaining run are retained, so later argument chronology can be composed. -/
theorem saved_apply (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (savedValue : Wasm.Value) (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records (ApplicationPreambleHistory.saved store frame world savedValue) current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ before rest out value endWorld,
 records=before++rest ∧
 JournalScopeHistory.ProjectedRun b before (ApplicationPreambleHistory.saved store frame world savedValue)
  ⟨out,setLocalFrame (setLocalFrame frame 3 savedValue) 4 value,ApplicationEvlisResult.applyCode,endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨out,setLocalFrame (setLocalFrame frame 3 savedValue) 4 value,ApplicationEvlisResult.applyCode,endWorld⟩ current ∧
 out.funcs=RepairedInitialization.allocated.funcs ∧ out.tables=RepairedInitialization.allocated.tables := by
 obtain ⟨first,second,third,entryRecord,childRecords,exitRecord,remaining,out,childEnd,bodyEnd,endWorld,value,value1,value2,
  split,_,preamble,_,exitActual,exitProjection,suffix⟩ :=
  ApplicationEvlisResult.saved_return b store frame world savedValue funcs instanceEq records current after next run direct
 change JournalScopeHistory.ProjectedRun b remaining
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ current at suffix
 rcases suffix.uncons with ⟨_,equal⟩ | ⟨writeRecord,rest,middle,action,writeSplit,writeActual,writeProjection,back⟩
 · subst current
   obtain ⟨depth,first⟩ := ApplicationPreambleHistory.direct_first direct
   simp [tail,RepairedReader.applicationAfterEvlis,toEList,firstInstr,firstInstrInstr,findFirstSome] at first
 · obtain ⟨slot,rfl,rfl⟩ := CollectorLocalWrite.browser_write 4 b out (setLocalFrame frame 3 savedValue) endWorld value
    (toEList (RepairedReader.applicationApplyCall++[.setLocal 5]++RepairedReader.applicationCollectCall)) action middle
    (by simpa only [tail,RepairedReader.applicationAfterEvlis,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using writeActual)
   have full := JournalScopeHistory.ProjectedRun.tail (JournalScopeHistory.ProjectedRun.tail preamble exitActual exitProjection)
    writeActual writeProjection
   have outFuncs := (StoreFunctionFrames.browser_run_funcs b _ _ _ full.to_browser_run).trans funcs
   have outTables := (StoreTableFrames.browser_run_tables b _ _ _ full.to_browser_run).trans tables
   exact ⟨([first,second,third,entryRecord]++childRecords)++[exitRecord,writeRecord],rest,out,value,endWorld,
    by simp [split,writeSplit,List.append_assoc],by simpa only [ApplicationEvlisResult.applyCode,List.append_assoc,List.cons_append,List.nil_append] using full,back,outFuncs,outTables⟩
end SectorLisp.WasmBridge.SavedApplicationPrefix
#print axioms SectorLisp.WasmBridge.SavedApplicationPrefix.saved_apply
