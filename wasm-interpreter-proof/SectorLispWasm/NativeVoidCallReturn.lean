import SectorLispWasm.CallerOpcodeExit
import SectorLispWasm.ApplicationCallPhases
import SectorLispWasm.ApplicationChildReturn
import SectorLispWasm.GuardBody

namespace SectorLisp.WasmBridge.NativeVoidCallReturn
open Wasm IrisWasm JournalFrameOrigins IrisWasm.Helpers.ReduceDetPrelude

def frame (owner : Instance) (args : List Wasm.Value) (locals : List ValueType) : Frame :=
 {inst:=owner,locs:=args++nZeros locals}
def childBody (body : Wasm.Expr) : List AdministrativeInstruction := [.label 0 [] (toEList body)]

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

/-- Starting at an actual zero-result native call, EVERY supplied projected run to this caller's
count-write source contains the real resolution, native entry and empty
child return. All records and actual projections are from that same run.
Normal child completion is a conclusion, not a future-success premise.
The closure/binding and input length remain explicit at this primitive phase. -/
theorem call_return (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (owner : Instance) (index address : Nat) (args : List Wasm.Value)
 (params locals : List ValueType) (body : Wasm.Expr)
 (tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (binding : caller.inst.funcs[index]?=some address)
 (inputLength : args.length=params.length)
 (closure : store.funcs[address]?=some
  (.funcNative owner (.tf params []) locals body))
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,caller,[.label 1 [] (vToEList args++ .basic (.call index)::tail)],world⟩ current)
 (owned : CallerOpcodeExit.Source (.setGlobal 1) current.code) :
 ∃ resolve entry pre returned rest out childEnd bodyEnd endWorld,
 records=resolve::entry::(pre++returned::rest) ∧
 BrowserStep b .internal
  ⟨store,caller,[.label 1 [] (vToEList args++ .basic (.call index)::tail)],world⟩
  ⟨store,caller,[.label 1 [] (vToEList args++ .invoke address::tail)],world⟩ ∧
 JournalScopeHistory.Projection resolve .internal
  ⟨store,caller,[.label 1 [] (vToEList args++ .basic (.call index)::tail)],world⟩
  ⟨store,caller,[.label 1 [] (vToEList args++ .invoke address::tail)],world⟩ ∧
 BrowserStep b .internal
  ⟨store,caller,[.label 1 [] (vToEList args++ .invoke address::tail)],world⟩
  ⟨store,caller,[.label 1 [] (.local 0 (frame owner args locals) (childBody body)::tail)],world⟩ ∧
 JournalScopeHistory.Projection entry .internal
  ⟨store,caller,[.label 1 [] (vToEList args++ .invoke address::tail)],world⟩
  ⟨store,caller,[.label 1 [] (.local 0 (frame owner args locals) (childBody body)::tail)],world⟩ ∧
 JournalScopeHistory.ProjectedRun b pre
  ⟨store,caller,[.label 1 [] (.local 0 (frame owner args locals) (childBody body)::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,frame owner args locals,childBody body,world⟩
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
   exact False.elim (no_call_source args index tail owned)
 · obtain ⟨rfl,rfl⟩ := ApplicationCallPhases.resolve_step b store caller world index address
    (vToEList args) tail (v_to_e_is_const_list _) binding action first actual
   subst records
   rcases back.uncons with ⟨_,equal⟩ | ⟨entry,afterEntry,second,action,split,entered,entryLocated,childRun⟩
   · subst current
     exact False.elim (no_invoke_source args address tail owned)
   · have exactEntry : action=.internal ∧ second=
      ⟨store,caller,[.label 1 [] (.local 0 (frame owner args locals) (childBody body)::tail)],world⟩ := by
      simpa only [frame,childBody,List.length_nil] using
       ApplicationCallPhases.native_step b store caller world address owner params [] locals
        body args tail closure inputLength action second entered
     obtain ⟨rfl,rfl⟩ := exactEntry
     subst afterCall
     obtain ⟨pre,returned,rest,out,childEnd,bodyEnd,endWorld,equal,parentPrefix,childPrefix,
      exitActual,exitLocated,suffix⟩ := CallerOpcodeExit.projected_void (.setGlobal 1) rfl b store caller
       (frame owner args locals) world (childBody body) tail afterEntry current childRun owned
     have embedded := ApplicationChildReturn.return_embedding returned out caller childEnd endWorld
      0 bodyEnd [] tail exitLocated
     exact ⟨resolve,entry,pre,returned,rest,out,childEnd,bodyEnd,endWorld,by simp [equal],
      actual,located,entered,entryLocated,parentPrefix,childPrefix,exitActual,exitLocated,embedded,suffix⟩

end SectorLisp.WasmBridge.NativeVoidCallReturn
#print axioms SectorLisp.WasmBridge.NativeVoidCallReturn.call_return
