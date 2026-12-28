import SectorLispWasm.CollectorLocalWrite
namespace SectorLisp.WasmBridge.ApplicationEvlisResult
open Wasm IrisWasm JournalFrameOrigins

private def tail := toEList RepairedReader.applicationAfterEvlis
def applyCode : List AdministrativeInstruction :=
 [.label 1 [] (toEList (RepairedReader.applicationApplyCall++[.setLocal 5]++RepairedReader.applicationCollectCall))]

/-- From the SAME real M4 saved suffix, derive the actual Evlis entry, all its
child records and its single-value completion before the specified collector.
No successful-child, record-count, initial local-slot or numerical premise is added. -/
theorem saved_return (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (savedValue : Wasm.Value) (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records (ApplicationPreambleHistory.saved store frame world savedValue) current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ first second third entryRecord childRecords exitRecord rest out childEnd bodyEnd endWorld value value1 value2,
 records=[first,second,third,entryRecord]++childRecords++exitRecord::rest ∧
 EntryObserved entryRecord 17 1 store (ApplicationEvlisHistory.childFrame value1 value2) ApplicationEvlisHistory.childBody ∧
 JournalScopeHistory.ProjectedRun b ([first,second,third,entryRecord]++childRecords)
  (ApplicationPreambleHistory.saved store frame world savedValue)
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b childRecords
  ⟨store,ApplicationEvlisHistory.childFrame value1 value2,ApplicationEvlisHistory.childBody,hitWorld world 4⟩
  ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection exitRecord .internal
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ current := by
 obtain ⟨value1,value2,first,second,third,entryRecord,remaining,split,entry,preamble,suffix⟩ :=
  ApplicationEvlisHistory.saved_evlis_prefix b store frame world savedValue funcs instanceEq records current after next run direct
 obtain ⟨childRecords,exitRecord,rest,out,childEnd,bodyEnd,endWorld,value,childSplit,parentPrefix,childPrefix,
  exitActual,exitProjection,back⟩ := ApplicationChildReturn.projected_one b store (setLocalFrame frame 3 savedValue)
   (ApplicationEvlisHistory.childFrame value1 value2) (hitWorld world 4) ApplicationEvlisHistory.childBody tail
    remaining current after next suffix direct
 exact ⟨first,second,third,entryRecord,childRecords,exitRecord,rest,out,childEnd,bodyEnd,endWorld,value,value1,value2,
  by simp [split,childSplit],entry,ApplicationChildExit.append preamble parentPrefix,childPrefix,exitActual,exitProjection,back⟩

/-- The actual Evlis completion is followed by the SAME setLocal4 record, which
writes the derived result and exposes the real Apply prefix. Its slot bound is
inferred from that actual write; the supplied suffix still reaches SAME direct16. -/
theorem saved_write4 (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (savedValue : Wasm.Value) (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records (ApplicationPreambleHistory.saved store frame world savedValue) current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ before entryRecord exitRecord writeRecord rest out childEnd bodyEnd endWorld value value1 value2,
 records=before++exitRecord::writeRecord::rest ∧ entryRecord∈before ∧
 EntryObserved entryRecord 17 1 store (ApplicationEvlisHistory.childFrame value1 value2) ApplicationEvlisHistory.childBody ∧
 JournalScopeHistory.ProjectedRun b before (ApplicationPreambleHistory.saved store frame world savedValue)
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 BrowserStep b .internal ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 Embedding exitRecord out out endWorld (setLocalFrame frame 3 savedValue) (setLocalFrame frame 3 savedValue)
  [.local 1 childEnd bodyEnd] [.basic (.const value)] ∧
 BrowserStep b .internal ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩
  ⟨out,setLocalFrame (setLocalFrame frame 3 savedValue) 4 value,applyCode,endWorld⟩ ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,setLocalFrame frame 3 savedValue,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩
  ⟨out,setLocalFrame (setLocalFrame frame 3 savedValue) 4 value,applyCode,endWorld⟩ ∧
 4<(setLocalFrame frame 3 savedValue).locs.length ∧
 (setLocalFrame (setLocalFrame frame 3 savedValue) 4 value).locs[4]?=some value ∧
 JournalScopeHistory.ProjectedRun b rest
  ⟨out,setLocalFrame (setLocalFrame frame 3 savedValue) 4 value,applyCode,endWorld⟩ current := by
 obtain ⟨first,second,third,entryRecord,childRecords,exitRecord,remaining,out,childEnd,bodyEnd,endWorld,value,value1,value2,
  split,entry,preamble,_,exitActual,exitProjection,suffix⟩ :=
  saved_return b store frame world savedValue funcs instanceEq records current after next run direct
 have leaf := ApplicationChildReturn.return_embedding exitRecord out (setLocalFrame frame 3 savedValue) childEnd endWorld
  1 bodyEnd [.basic (.const value)] tail exitProjection
 rcases suffix.uncons with ⟨_,equal⟩ | ⟨writeRecord,rest,middle,action,writeSplit,writeActual,writeProjection,back⟩
 · subst current
   obtain ⟨depth,first⟩ := ApplicationPreambleHistory.direct_first direct
   simp [tail,RepairedReader.applicationAfterEvlis,toEList,firstInstr,firstInstrInstr,findFirstSome] at first
 · obtain ⟨slot,rfl,rfl⟩ := CollectorLocalWrite.browser_write 4 b out (setLocalFrame frame 3 savedValue) endWorld value
    (toEList (RepairedReader.applicationApplyCall++[.setLocal 5]++RepairedReader.applicationCollectCall)) action middle (by simpa only [tail,RepairedReader.applicationAfterEvlis,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using writeActual)
   exact ⟨[first,second,third,entryRecord]++childRecords,entryRecord,exitRecord,writeRecord,rest,out,childEnd,bodyEnd,endWorld,value,value1,value2,
    by simp [split,writeSplit],by simp,entry,preamble,exitActual,leaf,writeActual,writeProjection,
    slot,List.getElem?_set_self slot,back⟩
end SectorLisp.WasmBridge.ApplicationEvlisResult
#print axioms SectorLisp.WasmBridge.ApplicationEvlisResult.saved_return
#print axioms SectorLisp.WasmBridge.ApplicationEvlisResult.saved_write4
