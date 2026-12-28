import SectorLispWasm.JournalScopeHistory
import SectorLispWasm.ApplicationPreambleHistory
import SectorLispWasm.CollectInvokeLeaf
namespace SectorLisp.WasmBridge.ApplicationRecordedSave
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
 action=.internal ∧ current=ApplicationPreambleHistory.saved store frame world value := by
 have flat : Reduce store frame [.basic (.const value),.basic (.setLocal 3)] store
  (setLocalFrame frame 3 value) [] := Reduce.setLocal rfl slot rfl
 have known := label_step (SectorLisp.WasmBridge.reduce_append flat tail)
 have exactStep := core_unique b store store frame (setLocalFrame frame 3 value) (hitWorld world 4)
  (assignCode value) [.label 1 [] tail] action current actual (by simpa [assignCode] using known) (by simp [assignCode,toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine])
  (by intro index depth;simp [assignCode,firstInstr,firstInstrInstr,findFirstSome])
  (by intro depth;simp [assignCode,firstInstr,firstInstrInstr,findFirstSome])
 exact exactStep


private theorem early_not_collect (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (current : BrowserConfig) (early : Early store frame world current)
 (depth : Nat) (first : firstInstr current.code=some (.invoke 16,depth)) : False := by
 cases early <;> simp_all [callCode,invokeCode,hostCode,readCode,beforeRead,assignCode,firstInstr,firstInstrInstr,findFirstSome]

private theorem open_early (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (records : List JournalFrameOrigins.StepRecord) (initial current : BrowserConfig)
 (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records initial current)
 (early : Early store frame world initial)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ first rest middle action, records=first::rest ∧ BrowserStep b action initial middle ∧
 JournalScopeHistory.Projection first action initial middle ∧
 JournalScopeHistory.ProjectedRun b rest middle current := by
 rcases run.uncons with ⟨_,equal⟩ | result
 · subst current
   obtain ⟨depth,first⟩ := ApplicationPreambleHistory.direct_first direct
   exact False.elim (early_not_collect store frame world initial early depth first)
 · exact result

/-- The real save is the fifth executed scope step of this SAME projected
history. Its parent record, source/result projection and actual prefix/suffix
are conclusions, with no global-presence or successful child premise. -/
theorem projected_observed_save (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (instanceEq : frame.inst=RepairedInitialization.inst) (slot : 3<frame.locs.length)
 (records : List JournalFrameOrigins.StepRecord) (current : BrowserConfig)
 (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records
  ⟨store,frame,[.label 1 [] (toEList EvalCallBody.application)],world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value r0 r1 r2 r3 savedRecord rest,
 records=[r0,r1,r2,r3,savedRecord]++rest ∧ sglobVal store frame.inst 1=some value ∧
 JournalScopeHistory.ProjectedRun b [r0,r1,r2,r3,savedRecord]
  ⟨store,frame,[.label 1 [] (toEList EvalCallBody.application)],world⟩
  (ApplicationPreambleHistory.saved store frame world value) ∧
 JournalScopeHistory.ProjectedRun b rest (ApplicationPreambleHistory.saved store frame world value) current ∧
 JournalScopeHistory.Projection savedRecord .internal
  ⟨store,frame,[.label 1 [] ([.basic (.const value),.basic (.setLocal 3)]++
   toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis))],hitWorld world 4⟩
  (ApplicationPreambleHistory.saved store frame world value) ∧ current.frame.locs[3]?=some value := by
 have path : JournalScopeHistory.ProjectedRun b records ⟨store,frame,callCode,world⟩ current := run
 obtain ⟨r0,rest0,c1,a0,split0,step0,p0,run1⟩ := open_early b store frame world _ _ current after next path .call direct
 obtain ⟨_,rfl⟩ := call_step b store frame world instanceEq a0 c1 step0
 obtain ⟨r1,rest1,c2,a1,split1,step1,p1,run2⟩ := open_early b store frame world _ _ current after next run1 .invoke direct
 obtain ⟨_,rfl⟩ := invoke_step b store frame world funcs a1 c2 step1
 obtain ⟨r2,rest2,c3,a2,split2,step2,p2,run3⟩ := open_early b store frame world _ _ current after next run2 .host direct
 obtain rfl := host_step b store frame world a2 c3 step2
 obtain ⟨r3,rest3,c4,a3,split3,step3,p3,run4⟩ := open_early b store frame world _ _ current after next run3 .read direct
 obtain ⟨value,found,_,rfl⟩ := ApplicationPreambleRead.browser_labeled_read b store frame (hitWorld world 4)
  (.basic (.setLocal 3)::tail) a3 c4 step3
 obtain ⟨savedRecord,rest,c5,a4,split4,step4,p4,run5⟩ :=
  open_early b store frame world _ _ current after next run4 (.assign value found) direct
 obtain ⟨rfl,rfl⟩ := assign_step b store frame world value slot a4 c5 step4
 have front := JournalScopeHistory.ProjectedRun.tail
  (JournalScopeHistory.ProjectedRun.tail (JournalScopeHistory.ProjectedRun.tail
   (JournalScopeHistory.ProjectedRun.tail (JournalScopeHistory.ProjectedRun.tail (.refl _) step0 p0) step1 p1) step2 p2) step3 p3) step4 p4
 have retained := NativeLocalSlots.application_tail_slot b store (setLocalFrame frame 3 value) (hitWorld world 4) value
  (ApplicationMarkSave.saved_slot frame value slot) (rest.map JournalFrameOrigins.StepRecord.action) current run5.to_browser_run
 exact ⟨value,r0,r1,r2,r3,savedRecord,rest,by simp [split0,split1,split2,split3,split4],found,front,run5,p4,retained⟩

/-- Project the same parent save record all the way to its actual setLocal3
leaf. The source/result contexts and parent store/world are preserved. -/
theorem save_projection (record : JournalFrameOrigins.StepRecord) (store : StoreRecord) (frame : Frame)
 (world : HostWorld) (value : Wasm.Value)
 (projected : JournalScopeHistory.Projection record .internal
  ⟨store,frame,[.label 1 [] ([.basic (.const value),.basic (.setLocal 3)]++
   toEList (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis))],hitWorld world 4⟩
  (ApplicationPreambleHistory.saved store frame world value)) :
 JournalFrameOrigins.Embedding record store store (hitWorld world 4) frame (setLocalFrame frame 3 value)
  [.basic (.const value),.basic (.setLocal 3)] [] := by
 have slice : JournalFrameOrigins.CoreSlice frame
  [.label 1 [] ([.basic (.const value),.basic (.setLocal 3)]++tail)]
  (setLocalFrame frame 3 value) [.label 1 [] tail]
  frame [.basic (.const value),.basic (.setLocal 3)] (setLocalFrame frame 3 value) [] := by
  apply JournalFrameOrigins.CoreSlice.label (depth:=1) (hole:=.rec_ [] 1 [] (.base [] tail) [])
  · apply (lfilled_Ind_Equivalent _ _ _ _).mp
    simp [lfilled,lfill,constList]
  · apply (lfilled_Ind_Equivalent _ _ _ _).mp
    simp [lfilled,lfill,constList]
 exact ⟨projected.1,projected.2.1,projected.2.2.1,projected.2.2.2.1,projected.2.2.2.2.1,
  .trans projected.2.2.2.2.2 slice⟩

/-- The actual native20 entry supplies instance, body, six slots and fixed
functions; the same projected collector history supplies its real save record. -/
theorem entry_projected_save (b : HostBindings) (store : StoreRecord) (arity : Nat)
 (frame : Frame) (code : List AdministrativeInstruction) (world : HostWorld)
 (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity store frame code)
 (records : List JournalFrameOrigins.StepRecord) (current : BrowserConfig)
 (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,frame,code,world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ value before savedRecord rest, records=before++savedRecord::rest ∧ before.length=4 ∧
 sglobVal store frame.inst 1=some value ∧
 JournalScopeHistory.ProjectedRun b (before++[savedRecord]) ⟨store,frame,code,world⟩
  (ApplicationPreambleHistory.saved store frame world value) ∧
 JournalScopeHistory.ProjectedRun b rest (ApplicationPreambleHistory.saved store frame world value) current ∧
 JournalFrameOrigins.Embedding savedRecord store store (hitWorld world 4) frame (setLocalFrame frame 3 value)
  [.basic (.const value),.basic (.setLocal 3)] [] ∧ current.frame.locs[3]?=some value := by
 obtain ⟨instanceEq,slots,_,shape⟩ := ApplicationMarkOrigins.entry_shape store arity frame code entry
 have funcs : store.funcs=RepairedInitialization.allocated.funcs := by cases entry;assumption
 rw [shape] at run ⊢
 obtain ⟨value,r0,r1,r2,r3,savedRecord,rest,equal,found,front,back,projection,slot⟩ :=
  projected_observed_save b store frame world funcs instanceEq (by omega) records current after next run direct
 exact ⟨value,[r0,r1,r2,r3],savedRecord,rest,equal,rfl,found,front,back,save_projection savedRecord store frame world value projection,slot⟩

end SectorLisp.WasmBridge.ApplicationRecordedSave
#print axioms SectorLisp.WasmBridge.ApplicationRecordedSave.projected_observed_save
#print axioms SectorLisp.WasmBridge.ApplicationRecordedSave.save_projection
#print axioms SectorLisp.WasmBridge.ApplicationRecordedSave.entry_projected_save
