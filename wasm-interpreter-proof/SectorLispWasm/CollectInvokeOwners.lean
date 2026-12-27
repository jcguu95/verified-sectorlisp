import SectorLispWasm.CollectCallerBridge
namespace SectorLisp.WasmBridge.CollectInvokeOwners
open Wasm
/-- A direct invoke16 source/result slice, with label contexts but no child local. -/
inductive DirectInvoke16 : Frame → List AdministrativeInstruction → Frame → List AdministrativeInstruction → Prop where
 | leaf (caller created : Frame) (args : List Wasm.Value) (arity : Nat) (body : List AdministrativeInstruction) :
   DirectInvoke16 caller (vToEList args++[.invoke 16]) caller [.local arity created body]
 | context {frame after : Frame} {depth : Nat} {hole : Lholed}
   {code whole next final : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (refilled : LfilledInd depth hole next final)
   (inner : DirectInvoke16 frame code after next) : DirectInvoke16 frame whole after final

/-- The innermost native caller of the same invoke16 slice, with exact contexts. -/
inductive OwnedInvoke16 (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (table : List FunctionClosure) (store : StoreRecord) (world : HostWorld) :
 Frame → List AdministrativeInstruction → Frame → List AdministrativeInstruction → Prop where
 | scope {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (origin : JournalFrameOrigins.NativeOrigin b records table store world arity frame code)
   (direct : DirectInvoke16 frame code after next) :
   OwnedInvoke16 b records table store world caller [.local arity frame code] caller [.local arity after next]
 | context {frame after : Frame} {depth : Nat} {hole : Lholed}
   {code whole next final : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (refilled : LfilledInd depth hole next final)
   (inner : OwnedInvoke16 b records table store world frame code after next) :
   OwnedInvoke16 b records table store world frame whole after final
 | child {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (inner : OwnedInvoke16 b records table store world frame code after next) :
   OwnedInvoke16 b records table store world caller [.local arity frame code] caller [.local arity after next]
private theorem free_projection {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : CollectCallScopes.codeFree whole) : CollectCallScopes.codeFree code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : CollectCallScopes.codeFree pre ∧ CollectCallScopes.codeFree code ∧ CollectCallScopes.codeFree post := by
      simpa [CollectCallScopes.code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : CollectCallScopes.codeFree pre ∧ CollectCallScopes.codeFree continuation ∧
        CollectCallScopes.codeFree inner ∧ CollectCallScopes.codeFree post := by
      simpa [CollectCallScopes.code_append,CollectCallScopes.codeFree,CollectCallScopes.instructionFree,and_assoc] using safe
    exact ih parts.2.2.1

private theorem origins_projection (b : HostBindings) (records : List JournalFrameOrigins.StepRecord) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) {depth : Nat} {hole : Lholed}
 {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
 (safe : JournalFrameOrigins.codeOrigins b records table s world whole) :
 JournalFrameOrigins.codeOrigins b records table s world code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have parts : JournalFrameOrigins.codeOrigins b records table s world pre ∧
   JournalFrameOrigins.codeOrigins b records table s world code ∧ JournalFrameOrigins.codeOrigins b records table s world post := by
   simpa [JournalFrameOrigins.code_append,and_assoc] using safe
  exact parts.2.1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have parts : JournalFrameOrigins.codeOrigins b records table s world pre ∧
   JournalFrameOrigins.codeOrigins b records table s world continuation ∧
   JournalFrameOrigins.codeOrigins b records table s world inner ∧ JournalFrameOrigins.codeOrigins b records table s world post := by
   simpa [JournalFrameOrigins.code_append,JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins,and_assoc] using safe
  exact ih parts.2.2.1

/-- Directness excludes child locals, so the same invocation makes its scope nonfree. -/
theorem direct_nonfree {frame after : Frame} {code next : List AdministrativeInstruction}
 (direct : DirectInvoke16 frame code after next) : ¬CollectCallScopes.codeFree code := by
 induction direct with
 | leaf created args arity body =>
   intro safe
   have parts := (CollectCallScopes.code_append _ _).mp safe
   simpa [CollectCallScopes.codeFree,CollectCallScopes.instructionFree] using parts.2
 | context filled refilled inner ih => exact fun safe => ih (free_projection filled safe)

/-- Project actual source origins through the exact historical source/result slice. -/
theorem slice_source_origins (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (table : List FunctionClosure) (store : StoreRecord) (world : HostWorld)
 {outer outerAfter frame after : Frame} {whole final code next : List AdministrativeInstruction}
 (slice : JournalFrameOrigins.CoreSlice outer whole outerAfter final frame code after next) :
 JournalFrameOrigins.codeOrigins b records table store world whole →
 JournalFrameOrigins.codeOrigins b records table store world code := by
 induction slice with
 | refl frame after code next => exact id
 | label filled refilled => exact origins_projection b records table store world filled
 | «local» =>
   intro safe
   simpa [JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins] using safe.1.2
 | trans first second ihFirst ihSecond => exact fun safe => ihSecond (ihFirst safe)

/-- Lift that same invoke16 leaf through every historical label/local context. -/
theorem slice_classify (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (table : List FunctionClosure) (store : StoreRecord) (world : HostWorld)
 {outer outerAfter frame after : Frame} {whole final code next : List AdministrativeInstruction}
 (slice : JournalFrameOrigins.CoreSlice outer whole outerAfter final frame code after next) :
 JournalFrameOrigins.codeOrigins b records table store world whole →
 (DirectInvoke16 frame code after next ∨ OwnedInvoke16 b records table store world frame code after next) →
 (DirectInvoke16 outer whole outerAfter final ∨ OwnedInvoke16 b records table store world outer whole outerAfter final) := by
 induction slice with
 | refl frame after code next => intro safe classified;exact classified
 | label filled refilled =>
   intro safe classified
   rcases classified with direct | owned
   · exact Or.inl (.context filled refilled direct)
   · exact Or.inr (.context filled refilled owned)
 | «local» =>
   intro safe classified
   rcases classified with direct | owned
   · exact Or.inr (.scope safe.1.1 direct)
   · exact Or.inr (.child owned)
 | trans first second ihFirst ihSecond =>
   intro safe classified
   exact ihFirst safe (ihSecond (slice_source_origins b records table store world first safe) classified)

/-- A collect entry in the specified actual record has an innermost native caller;
the enclosing initial scope is excluded by its independently proved freedom. -/
theorem observed_owned (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (table : List FunctionClosure) (record : JournalFrameOrigins.StepRecord)
 (arity : Nat) (store : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : JournalFrameOrigins.EntryObserved record 16 arity store created body)
 (origins : JournalFrameOrigins.codeOrigins b records table record.before.store record.before.world record.before.code)
 (free : CollectCallScopes.codeFree record.before.code) :
 OwnedInvoke16 b records table record.before.store record.before.world
  record.before.frame record.before.code record.after.frame record.after.code := by
 obtain ⟨caller,args,embedded⟩ := located
 have classified := slice_classify b records table record.before.store record.before.world
  embedded.2.2.2.2.2 origins (Or.inl (DirectInvoke16.leaf caller created args arity body))
 rcases classified with direct | owned
 · exact False.elim (direct_nonfree direct free)
 · exact owned

/-- Preserve the same innermost direct slice and its observed caller entry20. -/
theorem owned_caller (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records root parent)
 {outer outerAfter : Frame} {whole final : List AdministrativeInstruction}
 (owned : OwnedInvoke16 b records RepairedInitialization.allocated.funcs parent.store parent.world outer whole outerAfter final) :
 ∃ arity frame code after next record initialStore initialFrame start,
 record∈records ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record 20 arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ ⟨parent.store,frame,code,parent.world⟩) ∧
 DirectInvoke16 frame code after next := by
 induction owned with
 | @scope arity frame after caller code next origin direct =>
   obtain ⟨record,address,initialStore,initialFrame,start,member,entry,located,actions,path⟩ := origin
   have equal := CollectCallerBridge.scope_caller b root rootFuncs rootTables rootFrame rootCode records parent journal
    record member address arity initialStore initialFrame start entry located actions _ path (direct_nonfree direct)
   subst address
   exact ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,member,entry,located,⟨actions,path⟩,direct⟩
 | context filled refilled inner ih => exact ih
 | child inner ih => exact ih
private theorem values_shape (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : ActiveStackShape.codeShape code) : ActiveStackShape.codeShape (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem values_origins (b : HostBindings) (table : List FunctionClosure) (store : StoreRecord) (world : HostWorld)
 (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : JournalFrameOrigins.codeOrigins b [] table store world code) :
 JournalFrameOrigins.codeOrigins b [] table store world (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem values_frames (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : CallFrameInstances.codeFrames RepairedInitialization.inst code) :
 CallFrameInstances.codeFrames RepairedInitialization.inst (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨trivial,ih⟩

/-- The specified collector invocation slice in a real seeded initial-call history
has its same innermost caller scope, not merely some available caller body. -/
theorem initial_observed_owned (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List JournalFrameOrigins.StepRecord) (record : JournalFrameOrigins.StepRecord)
 (journal : JournalFrameOrigins.JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ record.before)
 (arity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : JournalFrameOrigins.EntryObserved record 16 arity entryStore created body) :
 OwnedInvoke16 b records RepairedInitialization.allocated.funcs record.before.store record.before.world
  record.before.frame record.before.code record.after.frame record.after.code := by
 have free := CollectCallerBridge.initial_call_free b store caller world index args funcs tables callerInst other
  (records.map JournalFrameOrigins.StepRecord.action) record.before (JournalFrameOrigins.to_browser_run b records _ _ journal)
 have origins := JournalFrameOrigins.journal_run_origins b records _ _ journal RepairedInitialization.allocated.funcs funcs
  (values_shape args _ (by simp [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst]))
  (values_origins b RepairedInitialization.allocated.funcs store world args _ (by simp [JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins]))
 exact observed_owned b records RepairedInitialization.allocated.funcs record arity entryStore created body located origins free

/-- The same collector slice has a prior observed caller entry20 and a fully
stateful scope history, retaining arbitrary seeded globals/memory. -/
theorem initial_observed_caller (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List JournalFrameOrigins.StepRecord) (record : JournalFrameOrigins.StepRecord)
 (journal : JournalFrameOrigins.JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ record.before)
 (arity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : JournalFrameOrigins.EntryObserved record 16 arity entryStore created body) :
 ∃ callerArity frame code after next callerRecord initialStore initialFrame start,
 callerRecord∈records ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 callerArity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved callerRecord 20 callerArity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,callerRecord.before.world⟩
  ⟨record.before.store,frame,code,record.before.world⟩) ∧ DirectInvoke16 frame code after next := by
 have owned := initial_observed_owned b store caller world index args funcs tables callerInst other records record journal
  arity entryStore created body located
 exact owned_caller b _ funcs tables callerInst
  (values_frames args _ (by simp [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames]))
  records record.before journal owned

/-- Also retain the exact same source/result slice in the enclosing invocation. -/
theorem owned_slice_caller (b : HostBindings) (root : BrowserConfig)
 (rootFuncs : root.store.funcs=RepairedInitialization.allocated.funcs)
 (rootTables : root.store.tables=RepairedInitialization.allocated.tables)
 (rootFrame : root.frame.inst=RepairedInitialization.inst)
 (rootCode : CallFrameInstances.codeFrames RepairedInitialization.inst root.code)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records root parent)
 {outer outerAfter : Frame} {whole final : List AdministrativeInstruction}
 (owned : OwnedInvoke16 b records RepairedInitialization.allocated.funcs parent.store parent.world outer whole outerAfter final) :
 ∃ arity frame code after next record initialStore initialFrame start,
 record∈records ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record 20 arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ ⟨parent.store,frame,code,parent.world⟩) ∧
 JournalFrameOrigins.CoreSlice outer whole outerAfter final frame code after next ∧ DirectInvoke16 frame code after next := by
 induction owned with
 | @scope arity frame after caller code next origin direct =>
   obtain ⟨record,address,initialStore,initialFrame,start,member,entry,located,actions,path⟩ := origin
   have equal := CollectCallerBridge.scope_caller b root rootFuncs rootTables rootFrame rootCode records parent journal
    record member address arity initialStore initialFrame start entry located actions _ path (direct_nonfree direct)
   subst address
   exact ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,member,entry,located,⟨actions,path⟩,.local,direct⟩
 | context filled refilled inner ih =>
   obtain ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,member,entry,located,path,slice,direct⟩ := ih
   exact ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,member,entry,located,path,
    .trans (.label filled refilled) slice,direct⟩
 | child inner ih =>
   obtain ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,member,entry,located,path,slice,direct⟩ := ih
   exact ⟨arity,frame,code,after,next,record,initialStore,initialFrame,start,member,entry,located,path,.trans .local slice,direct⟩

/-- Every specified collector record in the actual seeded journal has a prior
caller20 entry and exact innermost source/result slice in that same record. -/
theorem journal_observed_caller (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (records : List JournalFrameOrigins.StepRecord) (parent : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ parent)
 (record : JournalFrameOrigins.StepRecord) (member : record∈records)
 (arity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : JournalFrameOrigins.EntryObserved record 16 arity entryStore created body) :
 ∃ pre post callerArity frame code after next callerRecord initialStore initialFrame start,
 records=pre++record::post ∧
 JournalFrameOrigins.JournalRun b pre ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ record.before ∧
 BrowserStep b record.action record.before record.after ∧ JournalFrameOrigins.JournalRun b post record.after parent ∧
 callerRecord∈pre ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs 20 callerArity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved callerRecord 20 callerArity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,callerRecord.before.world⟩
  ⟨record.before.store,frame,code,record.before.world⟩) ∧
 JournalFrameOrigins.CoreSlice record.before.frame record.before.code record.after.frame record.after.code frame code after next ∧
 DirectInvoke16 frame code after next := by
 obtain ⟨pre,post,equal,front,actual,back⟩ := JournalFrameOrigins.split_member b records _ parent journal record member
 have owned := initial_observed_owned b store caller world index args funcs tables callerInst other pre record front
  arity entryStore created body located
 obtain ⟨callerArity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,callerMember,entry,callerLocated,path,slice,direct⟩ :=
  owned_slice_caller b _ funcs tables callerInst
   (values_frames args _ (by simp [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames])) pre record.before front owned
 exact ⟨pre,post,callerArity,frame,code,after,next,callerRecord,initialStore,initialFrame,start,
  equal,front,actual,back,callerMember,entry,callerLocated,path,slice,direct⟩

/-- Actual allocated export selection supplies the initial restriction for this
same collector slice; arbitrary seed globals/memory are preserved. -/
theorem exported_observed_owned (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs)
 (tables : store.tables=RepairedInitialization.allocated.tables)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (item : ModuleExport) (member : item∈RepairedInitialization.exports)
 (selected : item.desc=.func (.funcidx index))
 (records : List JournalFrameOrigins.StepRecord) (record : JournalFrameOrigins.StepRecord)
 (journal : JournalFrameOrigins.JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ record.before)
 (arity : Nat) (entryStore : StoreRecord) (created : Frame) (body : List AdministrativeInstruction)
 (located : JournalFrameOrigins.EntryObserved record 16 arity entryStore created body) :
 OwnedInvoke16 b records RepairedInitialization.allocated.funcs record.before.store record.before.world
  record.before.frame record.before.code record.after.frame record.after.code := by
 exact initial_observed_owned b store caller world index args funcs tables callerInst
  (CollectCallerBridge.export_index_ne item member index selected) records record journal arity entryStore created body located

end SectorLisp.WasmBridge.CollectInvokeOwners
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.direct_nonfree
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.slice_source_origins
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.slice_classify
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.observed_owned
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.owned_caller

#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.initial_observed_owned
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.initial_observed_caller

#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.owned_slice_caller
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.journal_observed_caller
#print axioms SectorLisp.WasmBridge.CollectInvokeOwners.exported_observed_owned
