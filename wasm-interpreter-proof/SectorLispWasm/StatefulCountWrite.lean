import SectorLispWasm.StatefulFrameOrigins
namespace SectorLisp.WasmBridge.StatefulCountWrite
open Wasm
private theorem filled_projection (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) {depth : Nat} {hole : Lholed}
 {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
 (safe : StatefulFrameOrigins.codeOrigins b root table s world whole) :
 StatefulFrameOrigins.codeOrigins b root table s world code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have parts : StatefulFrameOrigins.codeOrigins b root table s world pre ∧
   StatefulFrameOrigins.codeOrigins b root table s world code ∧ StatefulFrameOrigins.codeOrigins b root table s world post := by
   simpa [StatefulFrameOrigins.code_append,and_assoc] using safe
  exact parts.2.1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have parts : StatefulFrameOrigins.codeOrigins b root table s world pre ∧
   StatefulFrameOrigins.codeOrigins b root table s world continuation ∧
   StatefulFrameOrigins.codeOrigins b root table s world inner ∧ StatefulFrameOrigins.codeOrigins b root table s world post := by
   simpa [StatefulFrameOrigins.code_append,StatefulFrameOrigins.codeOrigins,StatefulFrameOrigins.instructionOrigins,and_assoc] using safe
  exact ih parts.2.2.1

/-- A stateful scope run has the earlier frame/code projection. -/
theorem scope_trace (b : HostBindings) (actions : List BrowserAction) (initial final : BrowserConfig)
 (run : BrowserRun b actions initial final) : NativeFrameOrigins.ScopeTrace initial.frame initial.code final.frame final.code := by
 induction run with
 | refl c => exact .refl _ _
 | tail path step ih => exact .host ih step

/-- The same innermost direct count-write scope has a stateful native origin,
not an independently selected scope or a containing body with another write. -/
theorem owned_stateful_origin (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s out : StoreRecord) (world : HostWorld) (frame after : Frame) (code next : List AdministrativeInstruction)
 (owned : NativeFrameOrigins.OwnedCountWrite table s out frame code after next)
 (safe : StatefulFrameOrigins.codeOrigins b root table s world code) :
 ∃ arity innerFrame innerCode innerAfter innerNext,
 StatefulFrameOrigins.NativeOrigin b root table s world arity innerFrame innerCode ∧
 NativeFrameOrigins.DirectCountWrite s out innerFrame innerCode innerAfter innerNext := by
 induction owned with
 | @scope arity innerFrame innerAfter caller innerCode innerNext origin direct =>
  have parts : StatefulFrameOrigins.NativeOrigin b root table s world arity innerFrame innerCode ∧
   StatefulFrameOrigins.codeOrigins b root table s world innerCode := by
   simpa [StatefulFrameOrigins.codeOrigins,StatefulFrameOrigins.instructionOrigins] using safe
  exact ⟨arity,innerFrame,innerCode,innerAfter,innerNext,parts.1,direct⟩
 | context filled refilled inner ih => exact ih (filled_projection b root table s world filled safe)
 | @child arity innerFrame innerAfter caller innerCode innerNext inner ih =>
  have parts : StatefulFrameOrigins.NativeOrigin b root table s world arity innerFrame innerCode ∧
   StatefulFrameOrigins.codeOrigins b root table s world innerCode := by
   simpa [StatefulFrameOrigins.codeOrigins,StatefulFrameOrigins.instructionOrigins] using safe
  exact ih parts.2

/-- Every actual initialized-prefix count change supplies the exact direct leaf
and its stateful native origin at the real current store/world. Numeric and
chronological parent-subprefix/PC hypotheses are not added. -/
theorem initialized_stateful_count_write (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (actions : List BrowserAction) (current final : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 ∃ arity innerFrame innerCode innerAfter innerNext,
 StatefulFrameOrigins.NativeOrigin b
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩
  RepairedInitialization.allocated.funcs current.store current.world arity innerFrame innerCode ∧
 NativeFrameOrigins.DirectCountWrite current.store final.store innerFrame innerCode innerAfter innerNext := by
 have owned := NativeFrameOrigins.initialized_count_write options b caller world index args callerInst actions current final run action step changed
 have origins := StatefulFrameOrigins.initialized_run_origins options b caller world index args actions current run
 exact owned_stateful_origin b _ RepairedInitialization.allocated.funcs current.store final.store current.world current.frame final.frame current.code final.code owned origins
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


/-- The address classified here is the same concrete entry carried by the
stateful scope history, with the actual entry store/world and scope run retained. -/
theorem origin_writer (b : HostBindings) (root : BrowserConfig) (s : StoreRecord) (world : HostWorld)
 (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (origin : StatefulFrameOrigins.NativeOrigin b root RepairedInitialization.allocated.funcs s world arity frame code)
 (writes : ¬NativeScopeWrites.codeFree code) :
 ∃ address initialStore initialWorld initialFrame start,
 StatefulFrameOrigins.Reached b root initialStore initialWorld ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,initialWorld⟩ ⟨s,frame,code,world⟩) ∧
 (address=12 ∨ address=16) := by
 obtain ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,actions,path⟩ := origin
 have projected := scope_trace b actions _ _ path
 have initialWrites : ¬NativeScopeWrites.codeFree start := fun free => writes (NativeFrameOrigins.trace_free projected free)
 exact ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,⟨actions,path⟩,
  entry_writer address arity initialFrame start initialStore entry initialWrites⟩

/-- Actual surrounding Core contexts are retained around the innermost direct
leaf and its stateful native origin. A containing scope is never substituted. -/
inductive OwnedStatefulCountWrite (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s out : StoreRecord) (world : HostWorld) :
 Frame → List AdministrativeInstruction → Frame → List AdministrativeInstruction → Prop where
 | scope {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (origin : StatefulFrameOrigins.NativeOrigin b root table s world arity frame code)
   (direct : NativeFrameOrigins.DirectCountWrite s out frame code after next) :
   OwnedStatefulCountWrite b root table s out world caller [.local arity frame code] caller [.local arity after next]
 | context {frame after : Frame} {depth : Nat} {hole : Lholed}
   {code whole next final : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (refilled : LfilledInd depth hole next final)
   (inner : OwnedStatefulCountWrite b root table s out world frame code after next) :
   OwnedStatefulCountWrite b root table s out world frame whole after final
 | child {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (inner : OwnedStatefulCountWrite b root table s out world frame code after next) :
   OwnedStatefulCountWrite b root table s out world caller [.local arity frame code] caller [.local arity after next]

/-- Strengthen the same real owned count-write witness, preserving every
source/result context and selecting the stateful origin at that exact leaf. -/
theorem owned_stateful (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s out : StoreRecord) (world : HostWorld) (frame after : Frame) (code next : List AdministrativeInstruction)
 (owned : NativeFrameOrigins.OwnedCountWrite table s out frame code after next)
 (safe : StatefulFrameOrigins.codeOrigins b root table s world code) :
 OwnedStatefulCountWrite b root table s out world frame code after next := by
 induction owned with
 | @scope arity innerFrame innerAfter caller innerCode innerNext origin direct =>
  have parts : StatefulFrameOrigins.NativeOrigin b root table s world arity innerFrame innerCode ∧
   StatefulFrameOrigins.codeOrigins b root table s world innerCode := by
   simpa [StatefulFrameOrigins.codeOrigins,StatefulFrameOrigins.instructionOrigins] using safe
  exact .scope parts.1 direct
 | context filled refilled inner ih => exact .context filled refilled (ih (filled_projection b root table s world filled safe))
 | @child arity innerFrame innerAfter caller innerCode innerNext inner ih =>
  have parts : StatefulFrameOrigins.NativeOrigin b root table s world arity innerFrame innerCode ∧
   StatefulFrameOrigins.codeOrigins b root table s world innerCode := by
   simpa [StatefulFrameOrigins.codeOrigins,StatefulFrameOrigins.instructionOrigins] using safe
  exact .child (ih parts.2)

/-- The exact innermost stateful write scope has entry12/16 and retains its
real entry store/world, root-reachability and stateful scope BrowserRun. -/
theorem owned_writer (b : HostBindings) (root : BrowserConfig) (s out : StoreRecord) (world : HostWorld)
 (frame after : Frame) (code next : List AdministrativeInstruction)
 (owned : OwnedStatefulCountWrite b root RepairedInitialization.allocated.funcs s out world frame code after next) :
 ∃ arity innerFrame innerCode innerAfter innerNext address initialStore initialWorld initialFrame start,
 StatefulFrameOrigins.Reached b root initialStore initialWorld ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,initialWorld⟩ ⟨s,innerFrame,innerCode,world⟩) ∧
 NativeFrameOrigins.DirectCountWrite s out innerFrame innerCode innerAfter innerNext ∧ (address=12 ∨ address=16) := by
 induction owned with
 | @scope arity innerFrame innerAfter caller innerCode innerNext origin direct =>
  obtain ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,path,writer⟩ :=
   origin_writer b root s world arity innerFrame innerCode origin (NativeFrameOrigins.direct_nonfree direct)
  exact ⟨arity,innerFrame,innerCode,innerAfter,innerNext,address,initialStore,initialWorld,initialFrame,start,reached,entry,path,direct,writer⟩
 | context filled refilled inner ih => exact ih
 | child inner ih => exact ih

/-- Every real count-changing step after an initialized-call prefix has an
innermost stateful writing scope with all real surrounding Core contexts. -/
theorem initialized_owned_count_write (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (actions : List BrowserAction) (current final : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 OwnedStatefulCountWrite b
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩
  RepairedInitialization.allocated.funcs current.store final.store current.world current.frame current.code final.frame final.code := by
 have owned := NativeFrameOrigins.initialized_count_write options b caller world index args callerInst actions current final run action step changed
 have origins := StatefulFrameOrigins.initialized_run_origins options b caller world index args actions current run
 exact owned_stateful b _ RepairedInitialization.allocated.funcs current.store final.store current.world current.frame final.frame current.code final.code owned origins

/-- Entry address12/16, actual direct leaf and fully stateful scope history
belong to the same innermost count-write scope at every real initialized prefix.
Chronological parent-subprefix, historical PC and numeric marks remain open. -/
theorem initialized_stateful_count_writer (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (actions : List BrowserAction) (current final : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 ∃ arity innerFrame innerCode innerAfter innerNext address initialStore initialWorld initialFrame start,
 StatefulFrameOrigins.Reached b
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ initialStore initialWorld ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 (∃ scopeActions, BrowserRun b scopeActions ⟨initialStore,initialFrame,start,initialWorld⟩
  ⟨current.store,innerFrame,innerCode,current.world⟩) ∧
 NativeFrameOrigins.DirectCountWrite current.store final.store innerFrame innerCode innerAfter innerNext ∧
 (address=12 ∨ address=16) := by
 exact owned_writer b _ current.store final.store current.world current.frame final.frame current.code final.code
  (initialized_owned_count_write options b caller world index args callerInst actions current final run action step changed)

end SectorLisp.WasmBridge.StatefulCountWrite
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.scope_trace
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.owned_stateful_origin
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.initialized_stateful_count_write

#print axioms SectorLisp.WasmBridge.StatefulCountWrite.origin_writer
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.owned_stateful
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.owned_writer
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.initialized_owned_count_write
#print axioms SectorLisp.WasmBridge.StatefulCountWrite.initialized_stateful_count_writer
