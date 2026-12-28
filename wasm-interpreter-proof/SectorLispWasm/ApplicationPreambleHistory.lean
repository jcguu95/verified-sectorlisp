import SectorLispWasm.ApplicationPreambleRead
import SectorLispWasm.CollectInvokeLeaf
namespace SectorLisp.WasmBridge.ApplicationPreambleHistory
open Wasm IrisWasm
private def tail : List AdministrativeInstruction :=
 toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis)
private def beforeRead : List AdministrativeInstruction :=
 [.basic (.getGlobal 1),.basic (.setLocal 3)]++tail
private def callCode : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const (.int32 4)),.basic (.call 3)]++beforeRead)]
private def invokeCode : List AdministrativeInstruction :=
 [.label 1 [] ([.basic (.const (.int32 4)),.invoke 3]++beforeRead)]
private def hostCode : List AdministrativeInstruction :=
 [.label 1 [] ([.callHost (.tf [.i32] []) (.hostfuncidx 3) [.int32 4]]++beforeRead)]
private def readCode : List AdministrativeInstruction := [.label 1 [] beforeRead]
private def assignCode (value : Wasm.Value) : List AdministrativeInstruction :=
 [.label 1 [] (.basic (.const value)::.basic (.setLocal 3)::tail)]
def saved (store : StoreRecord) (frame : Frame) (world : HostWorld) (value : Wasm.Value) : BrowserConfig :=
 ⟨store,setLocalFrame frame 3 value,[.label 1 [] tail],hitWorld world 4⟩

/-- The only phases preceding the actual save. Passive suffix calls do not
constitute an observed collector invocation. -/
private inductive Early (store : StoreRecord) (frame : Frame) (world : HostWorld) : BrowserConfig → Prop where
 | call : Early store frame world ⟨store,frame,callCode,world⟩
 | invoke : Early store frame world ⟨store,frame,invokeCode,world⟩
 | host : Early store frame world ⟨store,frame,hostCode,world⟩
 | read : Early store frame world ⟨store,frame,readCode,hitWorld world 4⟩
 | assign (value : Wasm.Value) (found : sglobVal store frame.inst 1=some value) :
   Early store frame world ⟨store,frame,assignCode value,hitWorld world 4⟩

private theorem label_step {store out : StoreRecord} {frame after : Frame}
 {code next : List AdministrativeInstruction} (actual : Reduce store frame code out after next) :
 Reduce store frame [.label 1 [] code] out after [.label 1 [] next] := by
 exact Reduce.label _ _ 1 (.rec_ [] 1 [] (.base [] []) []) actual
  (by simp [lfilled,lfill,constList]) (by simp [lfilled,lfill,constList])

/-- Determinism is used only at a specified nongrow/nontrap preamble opcode.
Later child executions retain both growth alternatives. -/
private theorem core_unique (b : HostBindings) (store out : StoreRecord) (frame after : Frame)
 (world : HostWorld) (code next : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,code,world⟩ current)
 (known : Reduce store frame code out after next) (pendingNone : toVal code=none)
 (noGrow : ∀ index depth, firstInstr code≠some (.basic (.growMemory index),depth))
 (noTrap : ∀ depth, firstInstr code≠some (.trap,depth)) :
 action=.internal ∧ current=⟨out,after,next,world⟩ := by
 cases actual with
 | internal actual =>
  rcases IrisWasm.reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · obtain ⟨index,depth,impossible⟩ := grow
    exact False.elim (noGrow index depth impossible)
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    exact False.elim (noTrap depth impossible)
 | host pending response => rw [pendingNone] at pending;contradiction

private theorem call_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (instanceEq : frame.inst=RepairedInitialization.inst) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,callCode,world⟩ current) :
 action=.internal ∧ current=⟨store,frame,invokeCode,world⟩ := by
 have binding : frame.inst.funcs[3]?=some 3 := by rw [instanceEq];rfl
 have flat : Reduce store frame [.basic (.call 3)] store frame [.invoke 3] := Reduce.call binding
 have known := label_step (SectorLisp.WasmBridge.reduce_context flat
  [.basic (.const (.int32 4))] beforeRead rfl)
 apply core_unique b store store frame frame world callCode invokeCode action current actual known (by simp [callCode,toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine])
 · intro index depth;simp [callCode,firstInstr,firstInstrInstr,findFirstSome]
 · intro depth;simp [callCode,firstInstr,firstInstrInstr,findFirstSome]

private theorem invoke_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,invokeCode,world⟩ current) :
 action=.internal ∧ current=⟨store,frame,hostCode,world⟩ := by
 have closure : store.funcs[3]?=some (.funcHost (.tf [.i32] []) (.hostfuncidx 3)) := by rw [funcs];rfl
 have flat : Reduce store frame [.basic (.const (.int32 4)),.invoke 3] store frame
  [.callHost (.tf [.i32] []) (.hostfuncidx 3) [.int32 4]] :=
  Reduce.invokeHost (vcs := [.int32 4]) (ves := [.basic (.const (.int32 4))]) (.funcHost (.tf [.i32] []) (.hostfuncidx 3)) 0 1 closure rfl rfl rfl rfl rfl
 have known := label_step (SectorLisp.WasmBridge.reduce_append flat beforeRead)
 apply core_unique b store store frame frame world invokeCode hostCode action current actual known (by simp [invokeCode,toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine])
 · intro index depth;simp [invokeCode,firstInstr,firstInstrInstr,findFirstSome]
 · intro depth;simp [invokeCode,firstInstr,firstInstrInstr,findFirstSome]

private theorem host_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,hostCode,world⟩ current) :
 current=⟨store,frame,readCode,hitWorld world 4⟩ := by
 have observed : toVal hostCode=some (.callHostV (.tf [.i32] []) (.hostfuncidx 3) [.int32 4]
  (.label [] 1 [] (.base [] beforeRead) [])) :=
  to_of_val (.callHostV (.tf [.i32] []) (.hostfuncidx 3) [.int32 4] (.label [] 1 [] (.base [] beforeRead) []))
 cases actual with
 | internal native => exact False.elim (reduce_val_false ⟨_,observed⟩ native)
 | host pending response =>
  rw [observed] at pending
  cases Option.some.inj pending
  have replyEq := Option.some.inj (response.2.symm.trans (browser_hit b store world 4).2)
  cases replyEq
  rfl

private theorem assign_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (value : Wasm.Value) (slot : 3<frame.locs.length) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,assignCode value,hitWorld world 4⟩ current) :
 current=saved store frame world value := by
 have flat : Reduce store frame [.basic (.const value),.basic (.setLocal 3)] store
  (setLocalFrame frame 3 value) [] := Reduce.setLocal rfl slot rfl
 have known := label_step (SectorLisp.WasmBridge.reduce_append flat tail)
 have exactStep := core_unique b store store frame (setLocalFrame frame 3 value) (hitWorld world 4)
  (assignCode value) [.label 1 [] tail] action current actual (by simpa [assignCode] using known) (by simp [assignCode,toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine])
  (by intro index depth;simp [assignCode,firstInstr,firstInstrInstr,findFirstSome])
  (by intro depth;simp [assignCode,firstInstr,firstInstrInstr,findFirstSome])
 exact exactStep.2

private theorem early_step (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst) (slot : 3<frame.locs.length)
 (action : BrowserAction) (c d : BrowserConfig) (early : Early store frame world c)
 (actual : BrowserStep b action c d) :
 Early store frame world d ∨ ∃ value, sglobVal store frame.inst 1=some value ∧ d=saved store frame world value := by
 cases early with
 | call => obtain ⟨_,rfl⟩ := call_step b store frame world instanceEq action d actual;exact .inl .invoke
 | invoke => obtain ⟨_,rfl⟩ := invoke_step b store frame world funcs action d actual;exact .inl .host
 | host => obtain rfl := host_step b store frame world action d actual;exact .inl .read
 | read =>
  obtain ⟨value,found,_,equal⟩ := ApplicationPreambleRead.browser_labeled_read b store frame (hitWorld world 4)
   (.basic (.setLocal 3)::tail) action d actual
  cases equal
  exact .inl (.assign value found)
 | assign value found => exact .inr ⟨value,found,assign_step b store frame world value slot action d actual⟩

private theorem early_or_history (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst) (slot : 3<frame.locs.length)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions ⟨store,frame,callCode,world⟩ current) :
 Early store frame world current ∨ ∃ value pre post,
 sglobVal store frame.inst 1=some value ∧ actions=pre++post ∧
 BrowserRun b pre ⟨store,frame,callCode,world⟩ (saved store frame world value) ∧
 BrowserRun b post (saved store frame world value) current ∧ current.frame.locs[3]?=some value := by
 generalize initialEq : (⟨store,frame,callCode,world⟩ : BrowserConfig)=initial at run
 revert initialEq
 induction run with
 | refl => intro initialEq; cases initialEq; exact .inl .call
 | @tail acts action initial middle final path actual ih =>
  intro initialEq
  rcases ih initialEq with early | ⟨value,pre,post,found,split,front,back,_⟩
  · rcases early_step b store frame world funcs instanceEq slot action middle final early actual with early | ⟨value,found,equal⟩
    · exact .inl early
    · subst final
      exact .inr ⟨value,acts++[action],[],found,by simp,by simpa [← initialEq] using BrowserRun.tail path actual,.refl _,ApplicationMarkSave.saved_slot frame value slot⟩
  · have next : BrowserRun b (post++[action]) (saved store frame world value) final := .tail back actual
    have retained : final.frame.locs[3]?=some value :=
     NativeLocalSlots.application_tail_slot b store (setLocalFrame frame 3 value) (hitWorld world 4) value
      (ApplicationMarkSave.saved_slot frame value slot) (post++[action]) final next
    exact .inr ⟨value,pre,post++[action],found,by simp [split,List.append_assoc],front,next,retained⟩

/-- An observed direct collector invocation is active, including label contexts. -/
theorem direct_first {frame after : Frame} {code next : List AdministrativeInstruction}
 (direct : CollectInvokeOwners.DirectInvoke16 frame code after next) :
 ∃ depth, firstInstr code=some (.invoke 16,depth) := by
 induction direct with
 | leaf created args arity body =>
  refine ⟨0,?_⟩
  rw [first_instr_const _ _ (v_to_e_is_const_list args)]
  simp [firstInstr,firstInstrInstr,findFirstSome]
 | context filled refilled inner ih =>
  obtain ⟨depth,first⟩ := ih
  exact ⟨_,starts_with_lfilled (.invoke 16) depth _ _ _ _ first ((lfilled_Ind_Equivalent _ _ _ _).mpr filled)⟩

private theorem early_not_collect (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (current : BrowserConfig) (early : Early store frame world current)
 (depth : Nat) (first : firstInstr current.code=some (.invoke 16,depth)) : False := by
 cases early <;> simp_all [callCode,invokeCode,hostCode,readCode,beforeRead,assignCode,firstInstr,firstInstrInstr,findFirstSome]

/-- Every specified actual application run reaching an observed collect16 passes
its real save point in that same run. The exact action split and both actual
subruns are conclusions, with no global-presence or child-success premise. -/
theorem observed_save (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst) (slot : 3<frame.locs.length)
 (actions : List BrowserAction) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : BrowserRun b actions ⟨store,frame,[.label 1 [] (toEList EvalCallBody.application)],world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value pre post, sglobVal store frame.inst 1=some value ∧ actions=pre++post ∧
 BrowserRun b pre ⟨store,frame,[.label 1 [] (toEList EvalCallBody.application)],world⟩ (saved store frame world value) ∧
 BrowserRun b post (saved store frame world value) current ∧ current.frame.locs[3]?=some value := by
 have path : BrowserRun b actions ⟨store,frame,callCode,world⟩ current := run
 rcases early_or_history b store frame world funcs instanceEq slot actions current path with early | history
 · obtain ⟨depth,first⟩ := direct_first direct
   exact False.elim (early_not_collect store frame world current early depth first)
 · exact history
/-- The observed caller's actual native20 entry supplies its instance, six
locals and body. No separate slot, argument-count or global-presence premise. -/
theorem entry_observed_save (b : HostBindings) (store : StoreRecord) (arity : Nat)
 (frame : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity store frame code)
 (actions : List BrowserAction) (current : BrowserConfig) (after : Frame) (next : List AdministrativeInstruction)
 (run : BrowserRun b actions ⟨store,frame,code,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value pre post, sglobVal store frame.inst 1=some value ∧ actions=pre++post ∧
 BrowserRun b pre ⟨store,frame,code,world⟩ (saved store frame world value) ∧
 BrowserRun b post (saved store frame world value) current ∧ current.frame.locs[3]?=some value := by
 obtain ⟨instanceEq,slots,_,shape⟩ := ApplicationMarkOrigins.entry_shape store arity frame code entry
 have funcs : store.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 rw [shape] at run ⊢
 exact observed_save b store frame world funcs instanceEq (by omega) actions current after next run direct

/-- The SAME innermost observed collector caller retains its parent journal
record/CoreSlice and its actual scope save history. Arbitrary seeded globals
and memory are retained; no future child execution or numeric bound is supplied. -/
theorem owned_observed_save (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records root parent)
 {outer outerAfter : Frame} {whole final : List AdministrativeInstruction}
 (owned : CollectInvokeOwners.OwnedInvoke16 b records RepairedInitialization.allocated.funcs
  parent.store parent.world outer whole outerAfter final) :
 ∃ arity frame code after next record initialStore initialFrame start value actions pre post,
 record∈records ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record 20 arity initialStore initialFrame start ∧
 sglobVal initialStore initialFrame.inst 1=some value ∧ actions=pre++post ∧
 BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ ⟨parent.store,frame,code,parent.world⟩ ∧
 BrowserRun b pre ⟨initialStore,initialFrame,start,record.before.world⟩ (saved initialStore initialFrame record.before.world value) ∧
 BrowserRun b post (saved initialStore initialFrame record.before.world value) ⟨parent.store,frame,code,parent.world⟩ ∧
 frame.locs[3]?=some value ∧
 JournalFrameOrigins.CoreSlice outer whole outerAfter final frame code after next ∧
 CollectInvokeOwners.DirectInvoke16 frame code after next := by
 obtain ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,args,calleeArity,created,body,
  member,entry,located,path,slice,direct,_,_⟩ :=
  CollectInvokeLeaf.owned_leaf_caller b root rootFuncs rootTables rootFrame rootCode records parent journal owned
 obtain ⟨actions,run⟩ := path
 obtain ⟨value,pre,post,found,split,front,back,slot⟩ :=
  entry_observed_save b initialStore arity initialFrame start record.before.world entry actions
   ⟨parent.store,frame,code,parent.world⟩ after next run direct
 exact ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,value,actions,pre,post,
  member,entry,located,found,split,run,front,back,slot,slice,direct⟩

end SectorLisp.WasmBridge.ApplicationPreambleHistory
#print axioms SectorLisp.WasmBridge.ApplicationPreambleHistory.direct_first
#print axioms SectorLisp.WasmBridge.ApplicationPreambleHistory.observed_save

#print axioms SectorLisp.WasmBridge.ApplicationPreambleHistory.entry_observed_save

#print axioms SectorLisp.WasmBridge.ApplicationPreambleHistory.owned_observed_save
