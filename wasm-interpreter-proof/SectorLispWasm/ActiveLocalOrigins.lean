import SectorLispWasm.ProjectedScopeOrigins
import SectorLispWasm.ApplicationChildExit
namespace SectorLisp.WasmBridge.ActiveLocalOrigins
open Wasm JournalFrameOrigins

/-- An actual local frame reached through label contexts and current child
locals. Passive administrative scopes are excluded by the actual stack shape. -/
inductive LocalAt : Frame → List AdministrativeInstruction → Nat → Frame → List AdministrativeInstruction → Prop where
 | here (caller : Frame) (arity : Nat) (child : Frame) (body : List AdministrativeInstruction) :
   LocalAt caller [.local arity child body] arity child body
 | label {caller : Frame} {depth arity : Nat} {hole : Lholed} {code whole body : List AdministrativeInstruction} {child : Frame}
   (filled : LfilledInd depth hole code whole) (inside : LocalAt caller code arity child body) :
   LocalAt caller whole arity child body
 | child {caller frame target : Frame} {arity wanted : Nat} {code body : List AdministrativeInstruction}
   (inside : LocalAt frame code wanted target body) : LocalAt caller [.local arity frame code] wanted target body

/-- The same source contains the specified active local through exact Core slices. -/
theorem LocalAt.slice {caller child : Frame} {code body : List AdministrativeInstruction} {arity : Nat}
 (active : LocalAt caller code arity child body) :
 ∃ parent, CoreSlice caller code caller code parent [.local arity child body] parent [.local arity child body] := by
 induction active with
 | here caller arity child body => exact ⟨caller,.refl _ _ _ _⟩
 | label filled inside ih => obtain ⟨parent,slice⟩ := ih;exact ⟨parent,.trans (.label filled filled) slice⟩
 | child inside ih => obtain ⟨parent,slice⟩ := ih;exact ⟨parent,.trans .local slice⟩

/-- Every currently active local has its entry and actual trace in the SAME
supplied parent records, not an independently constructed journal. -/
theorem LocalAt.origin {caller child : Frame} {code body : List AdministrativeInstruction} {arity : Nat}
 (active : LocalAt caller code arity child body) (b : HostBindings) (records : List StepRecord)
 (table : List FunctionClosure) (store : StoreRecord) (world : HostWorld)
 (tracked : JournalScopeHistory.codeOrigins b records table store world code) :
 JournalScopeHistory.NativeOrigin b records table store world arity child body := by
 obtain ⟨parent,slice⟩ := active.slice
 have inner := JournalScopeHistory.slice_source_origins b records table store world slice tracked
 exact inner.1.1

/-- Split the SAME projected history at any specified record-prefix boundary. -/
theorem split_records {b : HostBindings} {records : List StepRecord} {initial current : BrowserConfig}
 (run : JournalScopeHistory.ProjectedRun b records initial current) (left right : List StepRecord)
 (split : records=left++right) :
 ∃ middle, JournalScopeHistory.ProjectedRun b left initial middle ∧
 JournalScopeHistory.ProjectedRun b right middle current := by
 induction left generalizing records initial with
 | nil =>
  refine ⟨initial,.refl _,?_⟩
  rw [split] at run
  simpa only [List.nil_append] using run
 | cons first rest ih =>
  rcases run.uncons with ⟨empty,equal⟩ | ⟨record,remaining,middle,action,actualSplit,actual,projection,suffix⟩
  · rw [empty] at split
    simp at split
  · have parts : record=first ∧ remaining=rest++right := by simpa [actualSplit] using split
    obtain ⟨rfl,remainingEq⟩ := parts
    obtain ⟨last,front,back⟩ := ih suffix remainingEq
    have joined := ApplicationChildExit.append (JournalScopeHistory.ProjectedRun.tail (.refl _) actual projection) front
    exact ⟨last,by simpa using joined,back⟩

/-- Every active child at an arbitrary post-save application prefix was entered
after that saved mark, even during Evlis/Apply/GC or before child success/failure. -/
theorem saved_origins (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (mark : Wasm.Value) (records : List StepRecord) (current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b records (ApplicationPreambleHistory.saved store frame world mark) current) :
 JournalScopeHistory.codeOrigins b records store.funcs current.store current.world current.code := by
 exact ProjectedScopeOrigins.native_body_origins b store (setLocalFrame frame 3 mark) (hitWorld world 4) 1
  (RepairedReader.applicationEvlisCall++RepairedReader.applicationAfterEvlis) records current run

/-- The actual descendant entry occurs after the outer save in the supplied
original chronology; its entire current trace uses post-save parent records. -/
theorem saved_descendant (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (mark : Wasm.Value) (records original : List StepRecord) (outerSave : StepRecord) (current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b records (ApplicationPreambleHistory.saved store frame world mark) current)
 (chronology : (outerSave::records).Sublist original) (arity : Nat) (child : Frame) (body : List AdministrativeInstruction)
 (active : LocalAt current.frame current.code arity child body) :
 ∃ childEntry address initialStore initialFrame start trace,
 [outerSave,childEntry].Sublist original ∧
 StatefulFrameOrigins.NativeEntry store.funcs address arity initialStore initialFrame start ∧
 EntryObserved childEntry address arity initialStore initialFrame start ∧
 (childEntry::trace).Sublist records ∧
 JournalScopeHistory.ProjectedRun b trace ⟨initialStore,initialFrame,start,childEntry.before.world⟩
  ⟨current.store,child,body,current.world⟩ := by
 obtain ⟨childEntry,address,initialStore,initialFrame,start,trace,member,entry,located,order,path⟩ :=
  active.origin b records store.funcs current.store current.world (saved_origins b store frame world mark records current run)
 have ordered : [outerSave,childEntry].Sublist original :=
  ((List.singleton_sublist.mpr member).cons_cons outerSave).trans chronology
 exact ⟨childEntry,address,initialStore,initialFrame,start,trace,ordered,entry,located,order,path⟩
end SectorLisp.WasmBridge.ActiveLocalOrigins
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.LocalAt.slice
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.LocalAt.origin
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.split_records
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.saved_origins
#print axioms SectorLisp.WasmBridge.ActiveLocalOrigins.saved_descendant
