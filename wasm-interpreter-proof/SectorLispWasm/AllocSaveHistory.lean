import SectorLispWasm.NativeVoidCallReturn
import SectorLispWasm.AllocEntryOrigins
import SectorLispWasm.AllocLocalSlots
import SectorLispWasm.ApplicationPreambleRead
import SectorLispWasm.ActualGlobalRead

namespace SectorLisp.WasmBridge.AllocSaveHistory
open Wasm IrisWasm JournalFrameOrigins IrisWasm.Helpers.ReduceDetPrelude

def tail : List AdministrativeInstruction := toEList (AllocBody.body.drop 3)
def readCode : List AdministrativeInstruction := [.label 1 [] (.basic (.getGlobal 1)::.basic (.setLocal 2)::tail)]
def assignCode (value : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] (.basic (.const value)::.basic (.setLocal 2)::tail)]
def saved (store : StoreRecord) (caller : Frame) (world : HostWorld) (value : Wasm.Value) : BrowserConfig :=
 ⟨store,setLocalFrame caller 2 value,[.label 1 [] tail],world⟩

set_option maxRecDepth 100000 in
/-- Actual allocated tick6 closure, checked against the complete function table. -/
theorem allocated_tick : RepairedInitialization.allocated.funcs[6]?=some
 (.funcNative RepairedInitialization.inst (.tf [] []) [] GuardBody.tickBody) := by
 decide +kernel

private theorem no_early_source (value : Wasm.Value) :
 (¬ CallerOpcodeExit.Source (.setGlobal 1) readCode) ∧
 (¬ CallerOpcodeExit.Source (.setGlobal 1) (assignCode value)) := by
 constructor
 all_goals intro owned
 all_goals obtain ⟨depth,first⟩ := owned.first rfl
 all_goals simp [readCode,assignCode,firstInstr,firstInstrInstr,findFirstSome,tail] at first

/-- The SAME supplied history from the actual decoded alloc body to a caller
count-write source necessarily contains tick's real return, global1 read and
local2 save. Both actual steps/projections and the exact remaining records are
conclusions, with no phase-shape, slot/global-presence or future-return premise. -/
theorem projected_save (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (tickAddress : Nat) (records : List StepRecord) (current : BrowserConfig)
 (binding : caller.inst.funcs[6]?=some tickAddress)
 (closure : store.funcs[tickAddress]?=some (.funcNative owner (.tf [] []) [] GuardBody.tickBody))
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (toEList AllocBody.body)],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 ∃ tickRecords readRecord saveRecord rest out endWorld value,
 records=tickRecords++readRecord::saveRecord::rest ∧
 JournalScopeHistory.ProjectedRun b tickRecords
  ⟨store,caller,[.label 1 [] (toEList AllocBody.body)],world⟩ ⟨out,caller,readCode,endWorld⟩ ∧
 sglobVal out caller.inst 1=some value ∧
 BrowserStep b .internal ⟨out,caller,readCode,endWorld⟩ ⟨out,caller,assignCode value,endWorld⟩ ∧
 JournalScopeHistory.Projection readRecord .internal
  ⟨out,caller,readCode,endWorld⟩ ⟨out,caller,assignCode value,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,assignCode value,endWorld⟩ (saved out caller endWorld value) ∧
 JournalScopeHistory.Projection saveRecord .internal
  ⟨out,caller,assignCode value,endWorld⟩ (saved out caller endWorld value) ∧
 JournalScopeHistory.ProjectedRun b rest (saved out caller endWorld value) current ∧
 2<caller.locs.length ∧ current.frame.locs[2]?=some value := by
 obtain ⟨resolve,entry,pre,returned,suffix,out,childEnd,bodyEnd,endWorld,split,
  resolved,resolveLocated,entered,entryLocated,parentPrefix,childPrefix,returnActual,returnLocated,embedded,back⟩ :=
  NativeVoidCallReturn.call_return b store caller world owner 6 tickAddress [] [] [] GuardBody.tickBody
   (.basic (.getGlobal 1)::.basic (.setLocal 2)::tail) records current binding rfl closure run owned
 have tickRun : JournalScopeHistory.ProjectedRun b (resolve::entry::(pre++[returned]))
  ⟨store,caller,[.label 1 [] (toEList AllocBody.body)],world⟩ ⟨out,caller,readCode,endWorld⟩ := by
  have first := JournalScopeHistory.ProjectedRun.tail
   (JournalScopeHistory.ProjectedRun.tail (.refl _) resolved resolveLocated) entered entryLocated
  have joined := JournalScopeHistory.ProjectedRun.tail (ApplicationChildExit.append first parentPrefix)
   returnActual returnLocated
  have bodySplit : toEList AllocBody.body=.basic (.call 6)::.basic (.getGlobal 1)::.basic (.setLocal 2)::tail := by
   decide +kernel
  rw [bodySplit]
  simpa only [readCode,vToEList,List.map_nil,List.nil_append,List.cons_append,List.append_assoc] using joined
 rcases back.uncons with ⟨empty,equal⟩ | ⟨readRecord,afterRead,middle,action,readSplit,readActual,readLocated,readBack⟩
 · subst current
   exact False.elim ((no_early_source (.int32 0)).1 owned)
 · obtain ⟨value,found,rfl,rfl⟩ := ApplicationPreambleRead.browser_labeled_read b out caller endWorld
    (.basic (.setLocal 2)::tail) action middle readActual
   subst suffix
   rcases readBack.uncons with ⟨empty,equal⟩ | ⟨saveRecord,rest,next,action,saveSplit,saveActual,saveLocated,savedBack⟩
   · subst current
     exact False.elim ((no_early_source value).2 owned)
   · obtain ⟨bound,rfl,rfl⟩ := CollectorLocalWrite.browser_write 2 b out caller endWorld value tail action next saveActual
     have slot : current.frame.locs[2]?=some value := by
      exact (AllocLocalSlots.saved_tail_slot b out caller endWorld value .internal
       (saved out caller endWorld value) current saveActual _ savedBack.to_browser_run).2.2
     exact ⟨resolve::entry::(pre++[returned]),readRecord,saveRecord,rest,out,endWorld,value,
      by simp [split,saveSplit,List.append_assoc],tickRun,found,readActual,readLocated,saveActual,saveLocated,savedBack,bound,slot⟩

/-- A real allocated native12 entry supplies the initial body, instance and
four-local frame. The same original projected records then give the real save;
no separate caller shape, frame bound or primitive tick lookup is assumed. -/
theorem entry_projected_save (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (arity : Nat) (code : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 12 arity store caller code)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,code,world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 ∃ tickRecords readRecord saveRecord rest out endWorld value,
 records=tickRecords++readRecord::saveRecord::rest ∧
 JournalScopeHistory.ProjectedRun b tickRecords ⟨store,caller,code,world⟩ ⟨out,caller,readCode,endWorld⟩ ∧
 sglobVal out caller.inst 1=some value ∧
 BrowserStep b .internal ⟨out,caller,readCode,endWorld⟩ ⟨out,caller,assignCode value,endWorld⟩ ∧
 JournalScopeHistory.Projection readRecord .internal
  ⟨out,caller,readCode,endWorld⟩ ⟨out,caller,assignCode value,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,assignCode value,endWorld⟩ (saved out caller endWorld value) ∧
 JournalScopeHistory.Projection saveRecord .internal
  ⟨out,caller,assignCode value,endWorld⟩ (saved out caller endWorld value) ∧
 JournalScopeHistory.ProjectedRun b rest (saved out caller endWorld value) current ∧
 2<caller.locs.length ∧ current.frame.locs[2]?=some value := by
 obtain ⟨instanceEq,slots,arityEq,shape⟩ := AllocEntryOrigins.entry_shape store arity caller code entry
 have funcs : store.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 have binding : caller.inst.funcs[6]?=some 6 := by rw [instanceEq];rfl
 have closure := allocated_tick
 rw [←funcs] at closure
 rw [shape] at run ⊢
 exact projected_save b store caller world RepairedInitialization.inst 6 records current binding closure run owned

/-- The same original native12 save history identifies the physically mapped
read global and saves exactly its value; the caller slot at the endpoint still
contains that value. This is the global at the read, not a claim that the later
write sees the same old global. -/
theorem entry_physical_save (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (arity : Nat) (code : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 12 arity store caller code)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,code,world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 ∃ tickRecords readRecord saveRecord rest out endWorld address global,
 records=tickRecords++readRecord::saveRecord::rest ∧
 JournalScopeHistory.ProjectedRun b tickRecords ⟨store,caller,code,world⟩ ⟨out,caller,readCode,endWorld⟩ ∧
 caller.inst.globs[1]?=some address ∧ out.globals[address]?=some global ∧
 sglobVal out caller.inst 1=some global.val ∧
 BrowserStep b .internal ⟨out,caller,readCode,endWorld⟩ ⟨out,caller,assignCode global.val,endWorld⟩ ∧
 JournalScopeHistory.Projection readRecord .internal
  ⟨out,caller,readCode,endWorld⟩ ⟨out,caller,assignCode global.val,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,assignCode global.val,endWorld⟩ (saved out caller endWorld global.val) ∧
 JournalScopeHistory.Projection saveRecord .internal
  ⟨out,caller,assignCode global.val,endWorld⟩ (saved out caller endWorld global.val) ∧
 JournalScopeHistory.ProjectedRun b rest (saved out caller endWorld global.val) current ∧
 2<caller.locs.length ∧ current.frame.locs[2]?=some global.val := by
 obtain ⟨tickRecords,readRecord,saveRecord,rest,out,endWorld,value,split,tickRun,found,
  readActual,readLocated,saveActual,saveLocated,back,bound,slot⟩ :=
  entry_projected_save b store caller world arity code records current entry run owned
 obtain ⟨address,global,binding,lookup,rfl⟩ := ActualGlobalRead.physical_lookup 1 out caller value found
 exact ⟨tickRecords,readRecord,saveRecord,rest,out,endWorld,address,global,split,tickRun,binding,lookup,found,
  readActual,readLocated,saveActual,saveLocated,back,bound,slot⟩

end SectorLisp.WasmBridge.AllocSaveHistory
#print axioms SectorLisp.WasmBridge.AllocSaveHistory.allocated_tick
#print axioms SectorLisp.WasmBridge.AllocSaveHistory.projected_save
#print axioms SectorLisp.WasmBridge.AllocSaveHistory.entry_projected_save

#print axioms SectorLisp.WasmBridge.AllocSaveHistory.entry_physical_save
