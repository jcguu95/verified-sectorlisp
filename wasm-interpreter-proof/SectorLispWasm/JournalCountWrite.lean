import SectorLispWasm.JournalFrameOrigins
namespace SectorLisp.WasmBridge.JournalCountWrite
open Wasm
private theorem filled_projection (b : HostBindings) (records : List JournalFrameOrigins.StepRecord) (table : List FunctionClosure)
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

private theorem body_free (body : Wasm.Expr)
 (free : CountGlobalWrites.expressionWrites 1 body=false) : NativeScopeWrites.codeFree (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih =>
  have parts : CountGlobalWrites.instructionWrites 1 first=false ∧
   CountGlobalWrites.expressionWrites 1 rest=false := by
   simpa [CountGlobalWrites.expressionWrites] using free
  exact ⟨parts.1,ih parts.2⟩

private theorem writing_address (address : Nat) (owner : Instance) (tf : FunctionType)
 (locals : List ValueType) (body : Wasm.Expr)
 (lookup : RepairedInitialization.allocated.funcs[address]?=some (.funcNative owner tf locals body))
 (writes : CountGlobalWrites.expressionWrites 1 body=true) : address=12 ∨ address=16 := by
 have bounded : address<RepairedInitialization.allocated.funcs.length := by
  by_cases bounded : address<RepairedInitialization.allocated.funcs.length
  · exact bounded
  · have missing := List.getElem?_eq_none (l:=RepairedInitialization.allocated.funcs) (i:=address) (by omega)
    rw [lookup] at missing;contradiction
 have selected : ReachableNativeWriters.writesAt RepairedInitialization.allocated.funcs 1 address=true := by
  simp [ReachableNativeWriters.writesAt,lookup,writes]
 have member : address∈ReachableNativeWriters.writerAddresses RepairedInitialization.allocated.funcs 1 :=
  List.mem_filter.mpr ⟨List.mem_range.mpr bounded,selected⟩
 rw [ReachableNativeWriters.allocated_writers] at member
 simpa using member

private theorem entry_writer (address arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (store : StoreRecord) (entry : StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity store frame code)
 (writes : ¬NativeScopeWrites.codeFree code) : address=12 ∨ address=16 := by
 cases entry with
 | @native caller args owner tf locals body fixed lookup step shape =>
  have bodyWrites : CountGlobalWrites.expressionWrites 1 body=true := by
   cases computed : CountGlobalWrites.expressionWrites 1 body with
   | true => rfl
   | false =>
    have free : NativeScopeWrites.codeFree code := by
     rw [shape]
     exact ⟨⟨trivial,body_free body computed⟩,trivial⟩
    exact False.elim (writes free)
  have actual : RepairedInitialization.allocated.funcs[address]?=some (.funcNative owner tf locals body) := by
   rw [←fixed];exact lookup
  exact writing_address address owner tf locals body actual bodyWrites



/-- Actual source/result contexts retain the same direct leaf and the journal
entry observed in its innermost native scope. -/
inductive OwnedJournalCountWrite (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (table : List FunctionClosure) (s out : StoreRecord) (world : HostWorld) :
 Frame → List AdministrativeInstruction → Frame → List AdministrativeInstruction → Prop where
 | scope {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (origin : JournalFrameOrigins.NativeOrigin b records table s world arity frame code)
   (direct : NativeFrameOrigins.DirectCountWrite s out frame code after next) :
   OwnedJournalCountWrite b records table s out world caller [.local arity frame code] caller [.local arity after next]
 | context {frame after : Frame} {depth : Nat} {hole : Lholed}
   {code whole next final : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (refilled : LfilledInd depth hole next final)
   (inner : OwnedJournalCountWrite b records table s out world frame code after next) :
   OwnedJournalCountWrite b records table s out world frame whole after final
 | child {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (inner : OwnedJournalCountWrite b records table s out world frame code after next) :
   OwnedJournalCountWrite b records table s out world caller [.local arity frame code] caller [.local arity after next]

/-- Strengthen the same owned reduction with its exact scope's journal origin. -/
theorem owned_journal (b : HostBindings) (records : List JournalFrameOrigins.StepRecord) (table : List FunctionClosure)
 (s out : StoreRecord) (world : HostWorld) (frame after : Frame) (code next : List AdministrativeInstruction)
 (owned : NativeFrameOrigins.OwnedCountWrite table s out frame code after next)
 (safe : JournalFrameOrigins.codeOrigins b records table s world code) :
 OwnedJournalCountWrite b records table s out world frame code after next := by
 induction owned with
 | @scope arity innerFrame innerAfter caller innerCode innerNext origin direct =>
  have parts : JournalFrameOrigins.NativeOrigin b records table s world arity innerFrame innerCode ∧
   JournalFrameOrigins.codeOrigins b records table s world innerCode := by
   simpa [JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins] using safe
  exact .scope parts.1 direct
 | context filled refilled inner ih => exact .context filled refilled (ih (filled_projection b records table s world filled safe))
 | @child arity innerFrame innerAfter caller innerCode innerNext inner ih =>
  have parts : JournalFrameOrigins.NativeOrigin b records table s world arity innerFrame innerCode ∧
   JournalFrameOrigins.codeOrigins b records table s world innerCode := by
   simpa [JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins] using safe
  exact .child (ih parts.2)

/-- Classify the same concrete entry stored with this historical journal record. -/
theorem origin_writer (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (s : StoreRecord) (world : HostWorld) (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (origin : JournalFrameOrigins.NativeOrigin b records RepairedInitialization.allocated.funcs s world arity frame code)
 (writes : ¬NativeScopeWrites.codeFree code) :
 ∃ record address initialStore initialFrame start,
 record∈records ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ ⟨s,frame,code,world⟩) ∧
 (address=12 ∨ address=16) := by
 obtain ⟨record,address,initialStore,initialFrame,start,member,entry,located,actions,path⟩ := origin
 have projected := StatefulCountWrite.scope_trace b actions _ _ path
 have initialWrites : ¬NativeScopeWrites.codeFree start := fun free => writes (NativeFrameOrigins.trace_free projected free)
 exact ⟨record,address,initialStore,initialFrame,start,member,entry,located,⟨actions,path⟩,
  entry_writer address arity initialFrame start initialStore entry initialWrites⟩

/-- The innermost leaf, its actual record, historical invocation and entry12/16
are carried together with the real stateful scope history. -/
theorem owned_writer (b : HostBindings) (records : List JournalFrameOrigins.StepRecord)
 (s out : StoreRecord) (world : HostWorld) (frame after : Frame) (code next : List AdministrativeInstruction)
 (owned : OwnedJournalCountWrite b records RepairedInitialization.allocated.funcs s out world frame code after next) :
 ∃ arity innerFrame innerCode innerAfter innerNext record address initialStore initialFrame start,
 record∈records ∧ StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩ ⟨s,innerFrame,innerCode,world⟩) ∧
 NativeFrameOrigins.DirectCountWrite s out innerFrame innerCode innerAfter innerNext ∧ (address=12 ∨ address=16) := by
 induction owned with
 | @scope arity innerFrame innerAfter caller innerCode innerNext origin direct =>
  obtain ⟨record,address,initialStore,initialFrame,start,member,entry,located,path,writer⟩ :=
   origin_writer b records s world arity innerFrame innerCode origin (NativeFrameOrigins.direct_nonfree direct)
  exact ⟨arity,innerFrame,innerCode,innerAfter,innerNext,record,address,initialStore,initialFrame,start,member,entry,located,path,direct,writer⟩
 | context filled refilled inner ih => exact ih
 | child inner ih => exact ih

/-- Every count change at every specified actual initialized journal has its
innermost writing scope's journal origin, retaining all source/result contexts. -/
theorem initialized_owned_count_write (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (records : List JournalFrameOrigins.StepRecord) (current final : BrowserConfig)
 (run : JournalFrameOrigins.JournalRun b records
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 OwnedJournalCountWrite b records RepairedInitialization.allocated.funcs current.store final.store current.world
  current.frame current.code final.frame final.code := by
 have actual := JournalFrameOrigins.to_browser_run b records _ current run
 have owned := NativeFrameOrigins.initialized_count_write options b caller world index args callerInst
  (records.map JournalFrameOrigins.StepRecord.action) current final actual action step changed
 have origins := JournalFrameOrigins.initialized_journal_origins options b caller world index args records current run
 exact owned_journal b records RepairedInitialization.allocated.funcs current.store final.store current.world
  current.frame final.frame current.code final.code owned origins

/-- The same count-writing scope at every specified real initialized journal
has entry12/16 at an exact chronological parent split and historical invocation
slice, with its direct leaf and stateful scope BrowserRun. Numeric marks remain open. -/
theorem initialized_count_writer (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (records : List JournalFrameOrigins.StepRecord) (current final : BrowserConfig)
 (run : JournalFrameOrigins.JournalRun b records
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 ∃ arity innerFrame innerCode innerAfter innerNext record pre post address initialStore initialFrame start,
 records=pre++record::post ∧ JournalFrameOrigins.JournalRun b pre
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ record.before ∧
 BrowserStep b record.action record.before record.after ∧ JournalFrameOrigins.JournalRun b post record.after current ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩
  ⟨current.store,innerFrame,innerCode,current.world⟩) ∧
 NativeFrameOrigins.DirectCountWrite current.store final.store innerFrame innerCode innerAfter innerNext ∧
 (address=12 ∨ address=16) := by
 have owned := initialized_owned_count_write options b caller world index args callerInst records current final run action step changed
 obtain ⟨arity,innerFrame,innerCode,innerAfter,innerNext,record,address,initialStore,initialFrame,start,member,entry,located,path,direct,writer⟩ :=
  owned_writer b records current.store final.store current.world current.frame final.frame current.code final.code owned
 obtain ⟨pre,post,equal,front,actual,back⟩ := JournalFrameOrigins.split_member b records _ current run record member
 exact ⟨arity,innerFrame,innerCode,innerAfter,innerNext,record,pre,post,address,initialStore,initialFrame,start,equal,front,actual,back,entry,located,path,direct,writer⟩
end SectorLisp.WasmBridge.JournalCountWrite
#print axioms SectorLisp.WasmBridge.JournalCountWrite.owned_journal
#print axioms SectorLisp.WasmBridge.JournalCountWrite.origin_writer
#print axioms SectorLisp.WasmBridge.JournalCountWrite.owned_writer
#print axioms SectorLisp.WasmBridge.JournalCountWrite.initialized_owned_count_write
#print axioms SectorLisp.WasmBridge.JournalCountWrite.initialized_count_writer
