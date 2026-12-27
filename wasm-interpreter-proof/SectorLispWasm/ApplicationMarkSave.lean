import SectorLispWasm.NativeLocalSlots
import SectorLispWasm.ApplicationMarkOrigins
namespace SectorLisp.WasmBridge.ApplicationMarkSave
open Wasm
/-- The actual local3 assignment stores the value read at this save point. -/
theorem saved_slot (frame : Frame) (value : Wasm.Value) (slot : 3<frame.locs.length) :
 (setLocalFrame frame 3 value).locs[3]?=some value := by
 exact List.getElem?_set_self slot

/-- Actual getGlobal1/setLocal3 transitions use arbitrary globals/memory,
without a source heap, numerical mark bound or successful child premise. -/
theorem save_steps (store : StoreRecord) (frame : Frame) (global : Global)
 (callerInst : frame.inst=RepairedInitialization.inst) (slot : 3<frame.locs.length)
 (found : store.globals[1]?=some global) :
 ReduceTrans (store,frame,toEList RepairedReader.applicationSaveMark)
  (store,setLocalFrame frame 3 global.val,[]) := by
 have binding : frame.inst.globs[1]?=some 1 := by rw [callerInst];rfl
 have read : ReduceTuple (store,frame,toEList RepairedReader.applicationSaveMark)
  (store,frame,[.basic (.const global.val),.basic (.setLocal 3)]) := by
  simpa only [RepairedReader.applicationSaveMark,toEList,List.map_cons,List.map_nil,ReduceTuple,List.cons_append,List.nil_append]
   using reduce_append (global_read_step store frame 1 1 global binding found) [.basic (.setLocal 3)]
 have saved : ReduceTuple (store,frame,[.basic (.const global.val),.basic (.setLocal 3)])
  (store,setLocalFrame frame 3 global.val,[]) := Reduce.setLocal rfl slot rfl
 exact .tail (.tail .refl read) saved

/-- Construct the actual application20 hit4/read/save prefix before Evlis,
with exact state/world, any initial globals/memory and the actual frame slot. -/
theorem application_prefix (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld) (global : Global)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (callerInst : frame.inst=RepairedInitialization.inst) (slot : 3<frame.locs.length)
 (found : store.globals[1]?=some global) :
 ∃ actions, BrowserRun b actions ⟨store,frame,[.label 1 [] (toEList EvalCallBody.application)],world⟩
  ⟨store,setLocalFrame frame 3 global.val,[.label 1 []
   (toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis))],hitWorld world 4⟩ ∧
  (setLocalFrame frame 3 global.val).locs[3]?=some global.val := by
 have binding : frame.inst.funcs[3]?=some 3 := by rw [callerInst];rfl
 have closure : store.funcs[3]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)) := by rw [funcs];rfl
 obtain ⟨hitActions,hit⟩ := browser_hit_call b store frame world 3 4 binding closure
 obtain ⟨saveActions,save,_⟩ := browser_run_of_reduceTrans (save_steps store frame global callerInst slot found) b (hitWorld world 4)
 have body := browser_run_trans (browser_run_append hit
  (toEList (RepairedReader.applicationSaveMark++RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis)))
  (browser_run_append save (toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis)))
 refine ⟨hitActions++saveActions,?_,saved_slot frame global.val slot⟩
 simpa only [RepairedReader.application_body_split,toEList,List.map_append,List.append_assoc,
  appendBrowserConfig,labelBrowserConfig,List.map_cons,List.map_nil,const32,List.nil_append] using browser_run_label body 1 []

/-- The actual native20 entry supplies its instance, code and local3 slot;
no separate frame-size, initial-local or successful child assumption is needed. -/
theorem entry_prefix (b : HostBindings) (store : StoreRecord) (arity : Nat)
 (frame : Frame) (code : List AdministrativeInstruction) (world : HostWorld) (global : Global)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity store frame code)
 (found : store.globals[1]?=some global) :
 ∃ actions, BrowserRun b actions ⟨store,frame,code,world⟩
  ⟨store,setLocalFrame frame 3 global.val,[.label 1 []
   (toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis))],hitWorld world 4⟩ ∧
  (setLocalFrame frame 3 global.val).locs[3]?=some global.val := by
 obtain ⟨callerInst,slots,_,shape⟩ := ApplicationMarkOrigins.entry_shape store arity frame code entry
 have funcs : store.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 rw [shape]
 exact application_prefix b store frame world global funcs callerInst (by omega) found

/-- Every specified real suffix after that actual save point retains its value,
even through nested Evlis/Apply/GC or either memory.grow alternative. -/
theorem application_suffix (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld) (global : Global)
 (slot : 3<frame.locs.length) (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions ⟨store,setLocalFrame frame 3 global.val,[.label 1 []
  (toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis))],world⟩ current) :
 current.frame.locs[3]?=some global.val := by
 exact NativeLocalSlots.application_tail_slot b store _ world global.val (saved_slot frame global.val slot) actions current run
end SectorLisp.WasmBridge.ApplicationMarkSave
#print axioms SectorLisp.WasmBridge.ApplicationMarkSave.saved_slot
#print axioms SectorLisp.WasmBridge.ApplicationMarkSave.save_steps
#print axioms SectorLisp.WasmBridge.ApplicationMarkSave.application_prefix
#print axioms SectorLisp.WasmBridge.ApplicationMarkSave.application_suffix

#print axioms SectorLisp.WasmBridge.ApplicationMarkSave.entry_prefix
