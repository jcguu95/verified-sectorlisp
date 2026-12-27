import SectorLispWasm.ActiveStackShape

namespace SectorLisp.WasmBridge.StatefulFrameOrigins
open Wasm
/-- A real parent prefix reaches this store/world; outer frame/code are retained
as witnesses instead of equating them to the current inner native frame. -/
def Reached (b : HostBindings) (root : BrowserConfig) (s : StoreRecord) (world : HostWorld) : Prop :=
 ∃ actions frame code, BrowserRun b actions root ⟨s,frame,code,world⟩
inductive NativeEntry (table : List FunctionClosure) (address arity : Nat)
 (s : StoreRecord) (frame : Frame) (code : List AdministrativeInstruction) : Prop where
 | native {caller : Frame} {args : List Wasm.Value} {owner : Instance}
   {tf : FunctionType} {locals : List ValueType} {body : Wasm.Expr}
   (fixed : s.funcs=table) (lookup : s.funcs[address]?=some (.funcNative owner tf locals body))
   (step : Reduce s caller (vToEList args++[.invoke address]) s caller [.local arity frame code])
   (shape : code=[.label arity [] (toEList body)]) : NativeEntry table address arity s frame code

def NativeOrigin (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (arity : Nat) (frame : Frame)
 (code : List AdministrativeInstruction) : Prop :=
 ∃ address initialStore initialWorld initialFrame start,
 Reached b root initialStore initialWorld ∧ NativeEntry table address arity initialStore initialFrame start ∧
 ∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,initialWorld⟩ ⟨s,frame,code,world⟩

mutual
 def instructionOrigins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
  (s : StoreRecord) (world : HostWorld) : AdministrativeInstruction → Prop
  | .label _ continuation body => codeOrigins b root table s world continuation ∧ codeOrigins b root table s world body
  | .local arity frame body => NativeOrigin b root table s world arity frame body ∧ codeOrigins b root table s world body
  | _ => True
 def codeOrigins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
  (s : StoreRecord) (world : HostWorld) : List AdministrativeInstruction → Prop
  | [] => True
  | first::rest => instructionOrigins b root table s world first ∧ codeOrigins b root table s world rest
end
@[simp] theorem code_append (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (left right : List AdministrativeInstruction) :
 codeOrigins b root table s world (left++right) ↔ codeOrigins b root table s world left ∧ codeOrigins b root table s world right := by
 induction left with
 | nil => simp [codeOrigins]
 | cons first rest ih => simp [codeOrigins,ih,and_assoc]

private theorem basic_origins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (body : Wasm.Expr) : codeOrigins b root table s world (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem const_instruction (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : instructionOrigins b root table s world instruction := by
 cases instruction <;> simp_all [instructionOrigins,isConst]
private theorem const_origins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) (code : List AdministrativeInstruction)
 (constant : constList code=true) : codeOrigins b root table s world code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  exact ⟨const_instruction b root table s world first split.1,ih split.2⟩

private theorem filled_projection (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure) (s : StoreRecord) (world : HostWorld) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeOrigins b root table s world whole) : codeOrigins b root table s world code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : codeOrigins b root table s world pre ∧ codeOrigins b root table s world code ∧ codeOrigins b root table s world post := by
      simpa [code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeOrigins b root table s world pre ∧ codeOrigins b root table s world continuation ∧
        codeOrigins b root table s world inner ∧ codeOrigins b root table s world post := by
      simpa [code_append,codeOrigins,instructionOrigins,and_assoc] using safe
    exact ih parts.2.2.1

private theorem plain_origins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (code : List AdministrativeInstruction) (safe : ActiveStackShape.plain code) :
 codeOrigins b root table s world code := by
 induction code with
 | nil => trivial
 | cons first rest ih => cases first <;> simp_all [ActiveStackShape.plain,codeOrigins,instructionOrigins]

private theorem origin_const_prefix (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (pre code : List AdministrativeInstruction) (constant : constList pre=true) :
 codeOrigins b root table s world (pre++code) ↔ codeOrigins b root table s world code := by
 have safe := const_origins b root table s world pre constant
 simp [code_append,safe]

private theorem shape_plain (code : List AdministrativeInstruction) (safe : ActiveStackShape.plain code) : ActiveStackShape.codeShape code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  cases first <;> simp_all [ActiveStackShape.plain,ActiveStackShape.codeShape,ActiveStackShape.instructionShape]

private theorem shape_const_plain (code : List AdministrativeInstruction) (constant : constList code=true) : ActiveStackShape.plain code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  cases first <;> simp_all [isConst,ActiveStackShape.plain]
private theorem shape_const (code : List AdministrativeInstruction) (constant : constList code=true) : ActiveStackShape.codeShape code :=
 shape_plain code (shape_const_plain code constant)

private theorem shape_const_prefix (pre code : List AdministrativeInstruction) (constant : constList pre=true) :
 ActiveStackShape.codeShape (pre++code) ↔ ActiveStackShape.codeShape code := by
 have safe := shape_const pre constant
 simp [ActiveStackShape.code_append,constant,safe]
private theorem filled_shape {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : ActiveStackShape.codeShape whole) : ActiveStackShape.codeShape code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have part : ActiveStackShape.codeShape (code++post) := by
   simpa only [List.append_assoc,shape_const_prefix pre (code++post) constant] using safe
  exact ((ActiveStackShape.code_append code post).mp part).1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have prefixed : ActiveStackShape.codeShape (pre++([.label arity continuation inner]++post)) := by
   simpa only [List.append_assoc] using safe
  have part : ActiveStackShape.codeShape (.label arity continuation inner::post) := by
   simpa only [List.singleton_append] using (shape_const_prefix pre _ constant).mp prefixed
  exact ih part.1.2

private theorem filled_replace (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : ActiveStackShape.codeShape whole) (nonconstant : constList code=false)
 {next final : List AdministrativeInstruction} (refilled : LfilledInd depth hole next final)
 (nextSafe : codeOrigins b root table s world next) : codeOrigins b root table s world final := by
 induction filled generalizing next final with
 | lfilledBase pre code post constant =>
  have part : ActiveStackShape.codeShape (code++post) := by
   simpa only [List.append_assoc,shape_const_prefix pre (code++post) constant] using safe
  have passive : ActiveStackShape.plain post := by simpa [nonconstant] using ((ActiveStackShape.code_append code post).mp part).2
  cases refilled
  rw [List.append_assoc]
  apply (origin_const_prefix b root table s world _ _ constant).mpr
  exact (code_append b root table s world _ _).mpr ⟨nextSafe,plain_origins b root table s world _ passive⟩
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have prefixed : ActiveStackShape.codeShape (pre++([.label arity continuation inner]++post)) := by
   simpa only [List.append_assoc] using safe
  have part : ActiveStackShape.codeShape (.label arity continuation inner::post) := by
   simpa only [List.singleton_append] using (shape_const_prefix pre _ constant).mp prefixed
  have parts : ActiveStackShape.plain continuation ∧ ActiveStackShape.codeShape inner ∧ ActiveStackShape.plain post := by
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst,and_assoc] using part
  cases refilled with
  | lfilledRec depth pre arity continuation hole post next innerNext constant refilled =>
   have innerSafe := ih parts.2.1 nonconstant refilled nextSafe
   rw [List.append_assoc]
   apply (origin_const_prefix b root table s world _ _ constant).mpr
   have continueSafe := plain_origins b root table s world _ parts.1
   have postSafe := plain_origins b root table s world _ parts.2.2
   simpa [List.singleton_append,codeOrigins,instructionOrigins] using And.intro (And.intro continueSafe innerSafe) postSafe

/-- Pure reductions preserve histories at the same store/world; discarded
local scopes do not reappear in continuations or returned values. -/
theorem simple_origins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (code next : List AdministrativeInstruction)
 (step : ReduceSimple code next) (safe : codeOrigins b root table s world code) : codeOrigins b root table s world next := by
 cases step <;> simp_all [codeOrigins,instructionOrigins,code_append]
 all_goals apply const_origins <;> assumption

private theorem origin_core (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s out : StoreRecord) (world : HostWorld) (arity : Nat) (frame after : Frame)
 (code next : List AdministrativeInstruction) (origin : NativeOrigin b root table s world arity frame code)
 (step : Reduce s frame code out after next) : NativeOrigin b root table out world arity after next := by
 obtain ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,actions,path⟩ := origin
 exact ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,actions++[.internal],.tail path (.internal step)⟩

/-- Actual Core reductions update every surviving local history to the same
actual output store/world. Passive contexts contain no stale local histories. -/
theorem reduce_origins (b : HostBindings) (s out : StoreRecord) (frame after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s frame code out after next) :
 ∀ root table world, s.funcs=table → Reached b root s world → ActiveStackShape.codeShape code →
 codeOrigins b root table s world code → codeOrigins b root table out world next := by
 induction step <;> intro root table world fixed reached shape safe
 case simple step => exact simple_origins b root table _ world _ _ step safe
 all_goals try simp_all [codeOrigins,instructionOrigins,code_append,basic_origins]
 case invokeNative address cl t1s t2s ts body ves vcs n m k zs store caller created actual lookup closure values vn tk nt mt zero frameInst frameLocs =>
  have actualLookup : store.funcs[address]?=some (.funcNative actual (.tf t1s t2s) ts body) := by rw [fixed];exact lookup
  have actualCall : Reduce store caller (vToEList vcs++[.invoke address]) store caller
   [.local m created [.label m [] (toEList body)]] :=
   .invokeNative (.funcNative actual (.tf t1s t2s) ts body) t1s ts vcs n k zs actual actualLookup rfl rfl vn tk nt mt zero frameInst frameLocs
  exact ⟨address,store,world,created,[.label m [] (toEList body)],reached,NativeEntry.native fixed actualLookup actualCall rfl,[],.refl _⟩
 case label store frame inner whole nextStore nextFrame next final depth hole step filled refilled ih =>
  have source := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  have result := (lfilled_Ind_Equivalent _ _ _ _).mp refilled
  have innerSafe := filled_projection b root table store world source safe
  have innerShape := filled_shape source shape
  have nextSafe := ih root table world rfl reached innerShape innerSafe
  exact filled_replace b root table nextStore world source shape (ActiveStackShape.reduce_nonconstant _ _ _ _ _ _ step) result nextSafe
 case «local» store frame inner nextStore nextFrame next arity caller step ih =>
  have innerShape : ActiveStackShape.codeShape inner := by
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst] using shape
  exact ⟨origin_core b root table _ _ world _ _ _ _ _ safe.1 step,ih root table world rfl reached innerShape safe.2⟩

private theorem value_origins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (values : List Wasm.Value) : codeOrigins b root table s world (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem origin_value_prefix (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (s : StoreRecord) (world : HostWorld) (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 codeOrigins b root table s world (vToEList values++code) ↔ codeOrigins b root table s world code :=
 origin_const_prefix b root table s world _ _ (v_to_e_is_const_list values)
private theorem shape_value_prefix (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 ActiveStackShape.codeShape (vToEList values++code) ↔ ActiveStackShape.codeShape code :=
 shape_const_prefix _ _ (v_to_e_is_const_list values)

private theorem origin_host (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (arity : Nat) (action : BrowserAction) (c d : BrowserConfig)
 (origin : NativeOrigin b root table c.store c.world arity c.frame c.code) (step : BrowserStep b action c d) :
 NativeOrigin b root table d.store d.world arity d.frame d.code := by
 obtain ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,actions,path⟩ := origin
 exact ⟨address,initialStore,initialWorld,initialFrame,start,reached,entry,actions++[action],.tail path step⟩

private theorem llfill_host_origins (b : HostBindings) (root : BrowserConfig) (table : List FunctionClosure)
 (tf : FunctionType) (index : Nat) (args : List Wasm.Value) (s : StoreRecord) (world : HostWorld)
 (reply : HostReply) (response : BrowserResponse b tf index args s world reply) (hole : IrisWasm.Llholed)
 (shape : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]))
 (safe : codeOrigins b root table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])) :
 codeOrigins b root table reply.store reply.world (IrisWasm.llfill hole (vToEList reply.values)) := by
 induction hole with
 | base pre post =>
  have part : ActiveStackShape.codeShape ([.callHost tf (.hostfuncidx index) args]++post) := by
   simpa only [IrisWasm.llfill,List.append_assoc,shape_value_prefix] using shape
  have passive : ActiveStackShape.plain post := by
   simpa [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst] using part
  simp only [IrisWasm.llfill,List.append_assoc,origin_value_prefix]
  exact plain_origins b root table _ _ _ passive
 | label pre arity continuation hole post ih =>
  simp only [IrisWasm.llfill,shape_value_prefix] at shape
  simp only [IrisWasm.llfill,origin_value_prefix] at safe ⊢
  have shapeParts : ActiveStackShape.plain continuation ∧
   ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ ActiveStackShape.plain post := by
   simpa [IrisWasm.llfill,shape_value_prefix,ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst,and_assoc] using shape
  have originParts : codeOrigins b root table s world continuation ∧
   codeOrigins b root table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ codeOrigins b root table s world post := by
   simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using safe
  have inner := ih shapeParts.2.1 originParts.2.1
  have continueSafe := plain_origins b root table reply.store reply.world _ shapeParts.1
  have postSafe := plain_origins b root table reply.store reply.world _ shapeParts.2.2
  simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using
   And.intro continueSafe (And.intro inner postSafe)
 | «local» pre arity frame hole post ih =>
  simp only [IrisWasm.llfill,shape_value_prefix] at shape
  simp only [IrisWasm.llfill,origin_value_prefix] at safe ⊢
  have shapeParts : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ ActiveStackShape.plain post := by
   simpa [IrisWasm.llfill,shape_value_prefix,ActiveStackShape.codeShape,ActiveStackShape.instructionShape,isConst] using shape
  have originParts : NativeOrigin b root table s world arity frame (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧
   codeOrigins b root table s world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ codeOrigins b root table s world post := by
   simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using safe
  have pending : IrisWasm.toVal (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])=
   some (.callHostV tf (.hostfuncidx index) args hole) := by
   simpa only [IrisWasm.ofVal] using (IrisWasm.to_of_val (.callHostV tf (.hostfuncidx index) args hole))
  have actualStep : BrowserStep b (.host tf index args reply.store reply.values)
   ⟨s,frame,IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args],world⟩
   ⟨reply.store,frame,IrisWasm.llfill hole (vToEList reply.values),reply.world⟩ := .host pending response
  have nextOrigin := origin_host b root table arity _ _ _ originParts.1 actualStep
  have inner := ih shapeParts.1 originParts.2.1
  have postSafe := plain_origins b root table reply.store reply.world _ shapeParts.2
  simpa [IrisWasm.llfill,origin_value_prefix,codeOrigins,instructionOrigins,and_assoc] using
   And.intro nextOrigin (And.intro inner postSafe)

/-- Each real typed host response appends the exact projected BrowserStep to
all active scope histories. They end at the actual same returned store/world. -/
theorem browser_step_origins (b : HostBindings) (action : BrowserAction) (c d : BrowserConfig)
 (step : BrowserStep b action c d) (root : BrowserConfig) (table : List FunctionClosure)
 (fixed : c.store.funcs=table) (reached : Reached b root c.store c.world)
 (shape : ActiveStackShape.codeShape c.code) (safe : codeOrigins b root table c.store c.world c.code) :
 codeOrigins b root table d.store d.world d.code := by
 cases step with
 | internal native => exact reduce_origins b _ _ _ _ _ _ native root table _ fixed reached shape safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
   IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
  have fullShape : ActiveStackShape.codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by rw [source];exact shape
  have full : codeOrigins b root table store world (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by rw [source];exact safe
  exact llfill_host_origins b root table tf index args store world reply response hole fullShape full

/-- Every finite real parent prefix supplies reachable entry stores/worlds and
stateful local BrowserRun histories ending at its exact current store/world. -/
theorem browser_run_origins (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 ∀ table, initial.store.funcs=table → ActiveStackShape.codeShape initial.code →
 codeOrigins b initial table initial.store initial.world initial.code → codeOrigins b initial table final.store final.world final.code := by
 induction run with
 | refl c => intro table fixed shape safe;exact safe
 | @tail acts action c d e path step ih =>
  intro table fixed shape safe
  have current := ih table fixed shape safe
  have reached : Reached b c d.store d.world := ⟨acts,d.frame,d.code,path⟩
  have currentShape := ActiveStackShape.browser_run_shape b acts c d path shape
  have same := StoreFunctionFrames.browser_run_funcs b acts c d path
  exact browser_step_origins b action d e step c table (same.trans fixed) reached currentShape current

/-- Every local scope surviving a real initialized-call prefix has a concrete
native entry whose store/world occur at a real parent prefix and an actual scope
BrowserRun with fully correlated stores/worlds ending at the exact current state.
This does not identify the entry's historical instruction slice or numeric marks. -/
theorem initialized_run_origins (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 codeOrigins b ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩
  RepairedInitialization.allocated.funcs current.store current.world current.code := by
 apply browser_run_origins b actions _ current run
 · exact (RepairedReader.BrowserWarmup.restored_state options).funcs
 · apply (shape_value_prefix args _).mpr
   simp [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst]
 · apply (origin_value_prefix _ _ _ _ _ args _).mpr
   simp [codeOrigins,instructionOrigins]

end SectorLisp.WasmBridge.StatefulFrameOrigins

#print axioms SectorLisp.WasmBridge.StatefulFrameOrigins.code_append
#print axioms SectorLisp.WasmBridge.StatefulFrameOrigins.simple_origins
#print axioms SectorLisp.WasmBridge.StatefulFrameOrigins.reduce_origins
#print axioms SectorLisp.WasmBridge.StatefulFrameOrigins.browser_step_origins
#print axioms SectorLisp.WasmBridge.StatefulFrameOrigins.browser_run_origins
#print axioms SectorLisp.WasmBridge.StatefulFrameOrigins.initialized_run_origins
