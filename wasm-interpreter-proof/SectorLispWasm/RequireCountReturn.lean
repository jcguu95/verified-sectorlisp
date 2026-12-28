import SectorLispWasm.CallerOpcodeExit
import SectorLispWasm.ApplicationCallPhases
import SectorLispWasm.ApplicationChildReturn
import SectorLispWasm.GuardBody

namespace SectorLisp.WasmBridge.RequireCountReturn
open Wasm IrisWasm JournalFrameOrigins IrisWasm.Helpers.ReduceDetPrelude

def frame (owner : Instance) (ok code detail : Wasm.Value) : Frame :=
 {inst:=owner,locs:=[ok,code,detail]}
def body : List AdministrativeInstruction := [.label 0 [] (toEList GuardBody.requireBody)]

private theorem no_call_source (args : List Wasm.Value) (index : Nat)
 (tail : List AdministrativeInstruction)
 (owned : CallerOpcodeExit.Source (.setGlobal 1)
  [.label 1 [] (vToEList args++ .basic (.call index)::tail)]) : False := by
 obtain ⟨depth,first⟩ := owned.first rfl
 have known : firstInstr [.label 1 [] (vToEList args++ .basic (.call index)::tail)]=
  some (.basic (.call index),1) := by
  apply firstInstr_label
  rw [first_instr_const _ _ (v_to_e_is_const_list args)]
  simp [firstInstr,firstInstrInstr,findFirstSome]
 rw [known] at first
 simp at first

private theorem no_invoke_source (args : List Wasm.Value) (address : Nat)
 (tail : List AdministrativeInstruction)
 (owned : CallerOpcodeExit.Source (.setGlobal 1)
  [.label 1 [] (vToEList args++ .invoke address::tail)]) : False := by
 obtain ⟨depth,first⟩ := owned.first rfl
 have known : firstInstr [.label 1 [] (vToEList args++ .invoke address::tail)]=
  some (.invoke address,1) := by
  apply firstInstr_label
  rw [first_instr_const _ _ (v_to_e_is_const_list args)]
  simp [firstInstr,firstInstrInstr,findFirstSome]
 rw [known] at first
 simp at first

/-- Starting at the actual call5, EVERY supplied projected run to this caller's
count-write source contains the real resolution, native require entry and empty
child return. All records and actual projections are from that same run.
Normal child completion is a conclusion, not a future-success premise.
This theorem does not yet derive ok≠0 from the returned require history. -/
theorem call_return (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (address : Nat) (ok code detail : Wasm.Value)
 (tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (binding : caller.inst.funcs[5]?=some address)
 (closure : store.funcs[address]?=some
  (.funcNative owner (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .basic (.call 5)::tail)],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 ∃ resolve entry pre returned rest out childEnd bodyEnd endWorld,
 records=resolve::entry::(pre++returned::rest) ∧
 BrowserStep b .internal
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .basic (.call 5)::tail)],world⟩
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .invoke address::tail)],world⟩ ∧
 JournalScopeHistory.Projection resolve .internal
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .basic (.call 5)::tail)],world⟩
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .invoke address::tail)],world⟩ ∧
 BrowserStep b .internal
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .invoke address::tail)],world⟩
  ⟨store,caller,[.label 1 [] (.local 0 (frame owner ok code detail) body::tail)],world⟩ ∧
 JournalScopeHistory.Projection entry .internal
  ⟨store,caller,[.label 1 [] (vToEList [ok,code,detail]++ .invoke address::tail)],world⟩
  ⟨store,caller,[.label 1 [] (.local 0 (frame owner ok code detail) body::tail)],world⟩ ∧
 JournalScopeHistory.ProjectedRun b pre
  ⟨store,caller,[.label 1 [] (.local 0 (frame owner ok code detail) body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,frame owner ok code detail,body,world⟩
  ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] tail],endWorld⟩ ∧
 JournalScopeHistory.Projection returned .internal
  ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] tail],endWorld⟩ ∧
 Embedding returned out out endWorld caller caller [.local 0 childEnd bodyEnd] [] ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,caller,[.label 1 [] tail],endWorld⟩ current := by
 rcases run.uncons with ⟨_,equal⟩ | ⟨resolve,afterCall,first,action,split,actual,located,back⟩
 · subst current
   exact False.elim (no_call_source [ok,code,detail] 5 tail owned)
 · obtain ⟨rfl,rfl⟩ := ApplicationCallPhases.resolve_step b store caller world 5 address
    (vToEList [ok,code,detail]) tail (v_to_e_is_const_list _) binding action first actual
   subst records
   rcases back.uncons with ⟨_,equal⟩ | ⟨entry,afterEntry,second,action,split,entered,entryLocated,childRun⟩
   · subst current
     exact False.elim (no_invoke_source [ok,code,detail] address tail owned)
   · have exactEntry : action=.internal ∧ second=
      ⟨store,caller,[.label 1 [] (.local 0 (frame owner ok code detail) body::tail)],world⟩ := by
      simpa only [frame,body,nZeros,List.map_nil,List.append_nil,List.length_nil] using
       ApplicationCallPhases.native_step b store caller world address owner [.i32,.i32,.i32] [] []
        GuardBody.requireBody [ok,code,detail] tail closure rfl action second entered
     obtain ⟨rfl,rfl⟩ := exactEntry
     subst afterCall
     obtain ⟨pre,returned,rest,out,childEnd,bodyEnd,endWorld,equal,parentPrefix,childPrefix,
      exitActual,exitLocated,suffix⟩ := CallerOpcodeExit.projected_void (.setGlobal 1) rfl b store caller
       (frame owner ok code detail) world body tail afterEntry current childRun owned
     have embedded := ApplicationChildReturn.return_embedding returned out caller childEnd endWorld
      0 bodyEnd [] tail exitLocated
     exact ⟨resolve,entry,pre,returned,rest,out,childEnd,bodyEnd,endWorld,by simp [equal],
      actual,located,entered,entryLocated,parentPrefix,childPrefix,exitActual,exitLocated,embedded,suffix⟩

end SectorLisp.WasmBridge.RequireCountReturn
#print axioms SectorLisp.WasmBridge.RequireCountReturn.call_return
