import SectorLispWasm.ApplicationPreambleRead
namespace SectorLisp.WasmBridge.ActualGlobalRead
open Wasm

/-- An actual logical read value supplies its physical mapping and original
global. This is derived from the successful lookup, not an initial resource
assumption or an identity mapping premise. -/
theorem physical_lookup (index : Nat) (store : StoreRecord) (frame : Frame) (value : Wasm.Value)
 (actual : sglobVal store frame.inst index=some value) :
 ∃ address global, frame.inst.globs[index]?=some address ∧
 store.globals[address]?=some global ∧ global.val=value := by
 cases binding : frame.inst.globs[index]? with
 | none => simp [sglobVal,sglob,sglobInd,optionBind,binding] at actual
 | some address =>
  cases found : store.globals[address]? with
  | none => simp [sglobVal,sglob,sglobInd,optionBind,binding,found] at actual
  | some global =>
   have equal : global.val=value := by
    simpa [sglobVal,sglob,sglobInd,optionBind,binding,found] using actual
   exact ⟨address,global,rfl,found,equal⟩

/-- Every actual labeled browser count read returns that exact original global
value, with its real mapping and unchanged store/frame/world. -/
theorem browser_count_read (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,[.label 1 [] (.basic (.getGlobal 1)::tail)],world⟩ current) :
 action=.internal ∧ ∃ address global, frame.inst.globs[1]?=some address ∧
 store.globals[address]?=some global ∧
 current=⟨store,frame,[.label 1 [] (.basic (.const global.val)::tail)],world⟩ := by
 obtain ⟨value,found,internal,equal⟩ := ApplicationPreambleRead.browser_labeled_read b store frame world tail action current actual
 obtain ⟨address,global,binding,lookup,rfl⟩ := physical_lookup 1 store frame value found
 exact ⟨internal,address,global,binding,lookup,equal⟩
end SectorLisp.WasmBridge.ActualGlobalRead
#print axioms SectorLisp.WasmBridge.ActualGlobalRead.physical_lookup
#print axioms SectorLisp.WasmBridge.ActualGlobalRead.browser_count_read
