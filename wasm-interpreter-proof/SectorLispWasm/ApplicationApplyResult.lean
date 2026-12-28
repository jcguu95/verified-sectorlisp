import SectorLispWasm.ApplicationApplyHistory
namespace SectorLisp.WasmBridge.ApplicationApplyResult
open Wasm IrisWasm JournalFrameOrigins
private def tail := toEList ([Wasm.BasicInstruction.setLocal 5]++RepairedReader.applicationCollectCall)

/-- The SAME actual Apply suffix supplies its entry, arbitrary child history,
single-value completion and setLocal5 record. The real collector-read start is
a conclusion, with no child-success/initial-slot/count/seed premise. -/
theorem write5 (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs) (instanceEq : frame.inst=RepairedInitialization.inst)
 (records : List StepRecord) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,frame,ApplicationApplyHistory.initialCode,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ before entryRecord exitRecord writeRecord rest out childEnd bodyEnd endWorld value value0 value4 value2,
 records=before++exitRecord::writeRecord::rest ∧ entryRecord∈before ∧ frame.locs[4]?=some value4 ∧
 EntryObserved entryRecord 19 1 store (ApplicationApplyHistory.childFrame value0 value4 value2) ApplicationApplyHistory.childBody ∧
 JournalScopeHistory.ProjectedRun b before ⟨store,frame,ApplicationApplyHistory.initialCode,world⟩
  ⟨out,frame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 BrowserStep b .internal ⟨out,frame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,frame,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection exitRecord .internal
  ⟨out,frame,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,frame,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩ ∧
 BrowserStep b .internal ⟨out,frame,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩
  ⟨out,setLocalFrame frame 5 value,CollectorReadHistory.read3Code,endWorld⟩ ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,frame,[.label 1 [] (.basic (.const value)::tail)],endWorld⟩
  ⟨out,setLocalFrame frame 5 value,CollectorReadHistory.read3Code,endWorld⟩ ∧
 5<frame.locs.length ∧ (setLocalFrame frame 5 value).locs[5]?=some value ∧
 JournalScopeHistory.ProjectedRun b (before++[exitRecord,writeRecord])
  ⟨store,frame,ApplicationApplyHistory.initialCode,world⟩
  ⟨out,setLocalFrame frame 5 value,CollectorReadHistory.read3Code,endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,setLocalFrame frame 5 value,CollectorReadHistory.read3Code,endWorld⟩ current := by
 obtain ⟨value0,value4,value2,first,second,third,fourth,entryRecord,remaining,split,_,found4,_,entry,preamble,suffix⟩ :=
  ApplicationApplyHistory.projected_prefix b store frame world funcs instanceEq records current after next run direct
 obtain ⟨childRecords,exitRecord,returned,out,childEnd,bodyEnd,endWorld,value,childSplit,parentPrefix,_,exitActual,exitProjection,back⟩ :=
  ApplicationChildReturn.projected_one b store frame (ApplicationApplyHistory.childFrame value0 value4 value2) world
   ApplicationApplyHistory.childBody tail remaining current after next suffix direct
 have beforeRun := ApplicationChildExit.append preamble parentPrefix
 rcases back.uncons with ⟨_,equal⟩ | ⟨writeRecord,rest,middle,action,writeSplit,writeActual,writeProjection,last⟩
 · subst current
   obtain ⟨depth,first⟩ := ApplicationPreambleHistory.direct_first direct
   simp [tail,toEList,firstInstr,firstInstrInstr,findFirstSome] at first
 · obtain ⟨slot,rfl,rfl⟩ := CollectorLocalWrite.browser_write 5 b out frame endWorld value
    (toEList RepairedReader.applicationCollectCall) action middle
    (by simpa only [tail,toEList,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append] using writeActual)
   have full := JournalScopeHistory.ProjectedRun.tail (JournalScopeHistory.ProjectedRun.tail beforeRun exitActual exitProjection)
    writeActual writeProjection
   exact ⟨[first,second,third,fourth,entryRecord]++childRecords,entryRecord,exitRecord,writeRecord,rest,out,childEnd,bodyEnd,endWorld,
    value,value0,value4,value2,by simp [split,childSplit,writeSplit],by simp,found4,entry,beforeRun,exitActual,exitProjection,
    writeActual,writeProjection,slot,List.getElem?_set_self slot,by simpa [List.append_assoc,CollectorReadHistory.read3Code,RepairedReader.applicationCollectCall,toEList] using full,last⟩
end SectorLisp.WasmBridge.ApplicationApplyResult
#print axioms SectorLisp.WasmBridge.ApplicationApplyResult.write5
