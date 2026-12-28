import SectorLispWasm.ApplicationApplyResult
import SectorLispWasm.CollectorArgumentHistory
namespace SectorLisp.WasmBridge.ApplicationCollectorArguments
open Wasm JournalFrameOrigins
private def tail := toEList ([Wasm.BasicInstruction.setLocal 5]++RepairedReader.applicationCollectCall)

/-- From the real Apply start, the actual child result is written to local5 and
read by the SAME collector call. Local3 is identified with the already proved
M4 saved slot at the specified endpoint, never an added initial-slot bound. -/
theorem projected_arguments (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (instanceEq : caller.inst=RepairedInitialization.inst) (records : List StepRecord)
 (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction) (savedValue : Wasm.Value)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,ApplicationApplyHistory.initialCode,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next)
 (savedSlot : current.frame.locs[3]?=some savedValue) :
 ∃ before exitRecord writeRecord read3Record read5Record callRecord out childEnd bodyEnd endWorld result,
 records=before++[exitRecord,writeRecord,read3Record,read5Record,callRecord] ∧
 current=⟨out,setLocalFrame caller 5 result,CollectorReadHistory.invokeCode savedValue result,endWorld⟩ ∧
 (setLocalFrame caller 5 result).locs[5]?=some result ∧
 JournalScopeHistory.ProjectedRun b before ⟨store,caller,ApplicationApplyHistory.initialCode,world⟩
  ⟨out,caller,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection exitRecord .internal
  ⟨out,caller,[.label 1 [] (.local 1 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection writeRecord .internal
  ⟨out,caller,[.label 1 [] (.basic (.const result)::tail)],endWorld⟩
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.read3Code,endWorld⟩ ∧
 JournalScopeHistory.Projection read3Record .internal
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.read3Code,endWorld⟩
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.read5Code savedValue,endWorld⟩ ∧
 JournalScopeHistory.Projection read5Record .internal
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.read5Code savedValue,endWorld⟩
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.callCode savedValue result,endWorld⟩ ∧
 JournalScopeHistory.Projection callRecord .internal
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.callCode savedValue result,endWorld⟩
  ⟨out,setLocalFrame caller 5 result,CollectorReadHistory.invokeCode savedValue result,endWorld⟩ := by
 obtain ⟨before,entryRecord,exitRecord,writeRecord,rest,out,childEnd,bodyEnd,endWorld,result,value0,value4,value2,
  split,_,_,_,preamble,exitActual,exitProjection,_,writeProjection,_,slot5,full,back⟩ :=
  ApplicationApplyResult.write5 b store caller world funcs instanceEq records current after next run direct
 have outFuncs : out.funcs=RepairedInitialization.allocated.funcs :=
  (StoreFunctionFrames.browser_run_funcs b _ _ _ full.to_browser_run).trans funcs
 have outTables : out.tables=RepairedInitialization.allocated.tables :=
  (StoreTableFrames.browser_run_tables b _ _ _ full.to_browser_run).trans tables
 have outInst : (setLocalFrame caller 5 result).inst=RepairedInitialization.inst := instanceEq
 obtain ⟨mark,readValue,read3Record,read5Record,callRecord,restEq,found3,found5,currentEq,
  _,read3Projection,_,read5Projection,_,callProjection⟩ :=
  CollectorArgumentHistory.projected_arguments b out (setLocalFrame caller 5 result) endWorld
   outFuncs outTables outInst rest current after next back direct
 have sameResult : readValue=result := Option.some.inj (found5.symm.trans slot5)
 subst readValue
 have sameMark : mark=savedValue := by
  rw [currentEq] at savedSlot
  exact Option.some.inj (found3.symm.trans savedSlot)
 subst mark
 exact ⟨before,exitRecord,writeRecord,read3Record,read5Record,callRecord,out,childEnd,bodyEnd,endWorld,result,
  by simp [split,restEq],currentEq,slot5,preamble,exitActual,exitProjection,writeProjection,
  read3Projection,read5Projection,callProjection⟩
end SectorLisp.WasmBridge.ApplicationCollectorArguments
#print axioms SectorLisp.WasmBridge.ApplicationCollectorArguments.projected_arguments
