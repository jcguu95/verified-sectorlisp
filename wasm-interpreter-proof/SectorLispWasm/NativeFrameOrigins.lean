import SectorLispWasm.NativeScopeWrites

namespace SectorLisp.WasmBridge.NativeFrameOrigins
open Wasm
/-- Projection histories retain actual Core/typed-host steps and their frames
and code. Their existential stores/worlds are deliberately not equated across
steps; numerical store invariants require the full execution separately. -/
inductive ScopeTrace : Frame → List AdministrativeInstruction → Frame → List AdministrativeInstruction → Prop where
 | refl (frame : Frame) (code : List AdministrativeInstruction) : ScopeTrace frame code frame code
 | core {initial current final : Frame} {code before after : List AdministrativeInstruction}
   (path : ScopeTrace initial code current before) {s out : StoreRecord}
   (step : Reduce s current before out final after) : ScopeTrace initial code final after
 | host {initial : Frame} {code : List AdministrativeInstruction} {b : HostBindings}
   {action : BrowserAction} {c d : BrowserConfig}
   (path : ScopeTrace initial code c.frame c.code) (step : BrowserStep b action c d) :
   ScopeTrace initial code d.frame d.code

/-- A native-entry witness contains the actual fetched closure, actual Core
invocation and exact frame/body it creates. It is not a successful-callee run. -/
inductive NativeEntry (table : List FunctionClosure) (address arity : Nat)
 (frame : Frame) (code : List AdministrativeInstruction) : Prop where
 | native {s : StoreRecord} {caller : Frame} {args : List Wasm.Value}
   {owner : Instance} {tf : FunctionType} {locals : List ValueType} {body : Wasm.Expr}
   (fixed : s.funcs=table) (lookup : s.funcs[address]?=some (.funcNative owner tf locals body))
   (step : Reduce s caller (vToEList args++[.invoke address]) s caller [.local arity frame code])
   (shape : code=[.label arity [] (toEList body)]) : NativeEntry table address arity frame code

def NativeOrigin (table : List FunctionClosure) (arity : Nat) (frame : Frame)
 (code : List AdministrativeInstruction) : Prop :=
 ∃ address initial start, NativeEntry table address arity initial start ∧ ScopeTrace initial start frame code

mutual
 def instructionOrigins (table : List FunctionClosure) : AdministrativeInstruction → Prop
  | .label _ continuation body => codeOrigins table continuation ∧ codeOrigins table body
  | .local arity frame body => NativeOrigin table arity frame body ∧ codeOrigins table body
  | _ => True
 def codeOrigins (table : List FunctionClosure) : List AdministrativeInstruction → Prop
  | [] => True
  | first::rest => instructionOrigins table first ∧ codeOrigins table rest
end
@[simp] theorem code_append (table : List FunctionClosure) (left right : List AdministrativeInstruction) :
 codeOrigins table (left++right) ↔ codeOrigins table left ∧ codeOrigins table right := by
 induction left with
 | nil => simp [codeOrigins]
 | cons first rest ih => simp [codeOrigins,ih,and_assoc]

private theorem basic_origins (table : List FunctionClosure) (body : Wasm.Expr) : codeOrigins table (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩
private theorem const_instruction (table : List FunctionClosure) (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : instructionOrigins table instruction := by
 cases instruction <;> simp_all [instructionOrigins,isConst]
private theorem const_origins (table : List FunctionClosure) (code : List AdministrativeInstruction)
 (constant : constList code=true) : codeOrigins table code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  exact ⟨const_instruction table first split.1,ih split.2⟩

private theorem filled_projection (table : List FunctionClosure) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeOrigins table whole) : codeOrigins table code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : codeOrigins table pre ∧ codeOrigins table code ∧ codeOrigins table post := by
      simpa [code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeOrigins table pre ∧ codeOrigins table continuation ∧
        codeOrigins table inner ∧ codeOrigins table post := by
      simpa [code_append,codeOrigins,instructionOrigins,and_assoc] using safe
    exact ih parts.2.2.1

private theorem filled_replace (table : List FunctionClosure) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeOrigins table whole) {next final : List AdministrativeInstruction}
    (refilled : LfilledInd depth hole next final) (nextSafe : codeOrigins table next) :
    codeOrigins table final := by
  induction filled generalizing next final with
  | lfilledBase pre code post constant =>
    have parts : codeOrigins table pre ∧ codeOrigins table code ∧ codeOrigins table post := by
      simpa [code_append,and_assoc] using safe
    cases refilled
    exact (code_append table _ _).mpr ⟨(code_append table _ _).mpr ⟨parts.1,nextSafe⟩,parts.2.2⟩
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeOrigins table pre ∧ codeOrigins table continuation ∧
        codeOrigins table inner ∧ codeOrigins table post := by
      simpa [code_append,codeOrigins,instructionOrigins,and_assoc] using safe
    cases refilled with
    | lfilledRec depth pre arity continuation hole post next innerNext constant refilled =>
      have innerSafe := ih parts.2.2.1 refilled nextSafe
      exact (code_append table _ _).mpr ⟨(code_append table _ _).mpr
        ⟨parts.1,⟨⟨parts.2.1,innerSafe⟩,trivial⟩⟩,parts.2.2.2⟩


/-- Pure Core reductions retain native-entry origins in every surviving local
frame. Return/trap discard scopes; labels retain both continuations and bodies. -/
theorem simple_origins (table : List FunctionClosure) (code next : List AdministrativeInstruction)
 (step : ReduceSimple code next) (safe : codeOrigins table code) : codeOrigins table next := by
 cases step <;> simp_all [codeOrigins,instructionOrigins,code_append]
 all_goals apply const_origins <;> assumption

private theorem origin_core (table : List FunctionClosure) (arity : Nat) (frame after : Frame)
 (code next : List AdministrativeInstruction) (s out : StoreRecord)
 (origin : NativeOrigin table arity frame code) (step : Reduce s frame code out after next) :
 NativeOrigin table arity after next := by
 obtain ⟨address,initial,start,entry,path⟩ := origin
 exact ⟨address,initial,start,entry,ScopeTrace.core path step⟩

/-- Every actual Core step preserves exact native-entry/code origins through
nested frames, or creates an origin from its actual native invocation. -/
theorem reduce_origins (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 ∀ table, s.funcs=table → codeOrigins table code → codeOrigins table next := by
 induction step <;> intro table fixed safe
 case simple step => exact simple_origins table _ _ step safe
 all_goals try simp_all [codeOrigins,instructionOrigins,code_append,basic_origins]
 case invokeNative address cl t1s t2s ts body ves vcs n m k zs store caller created actual lookup closure values vn tk nt mt zero frameInst frameLocs =>
  have actualLookup : store.funcs[address]?=some (.funcNative actual (.tf t1s t2s) ts body) := by
   rw [fixed];exact lookup
  have actualCall : Reduce store caller (vToEList vcs++[.invoke address]) store caller
    [.local m created [.label m [] (toEList body)]] :=
   .invokeNative (.funcNative actual (.tf t1s t2s) ts body) t1s ts vcs n k zs actual
    actualLookup rfl rfl vn tk nt mt zero frameInst frameLocs
  exact ⟨address,created,[.label m [] (toEList body)],NativeEntry.native fixed actualLookup actualCall rfl,ScopeTrace.refl _ _⟩
 case label store frame inner whole nextStore nextFrame next final depth hole step filled refilled ih =>
  have innerSafe := filled_projection table ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe
  exact filled_replace table ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe
   ((lfilled_Ind_Equivalent _ _ _ _).mp refilled) (ih innerSafe)
 case «local» store frame inner nextStore nextFrame next arity caller step =>
  exact origin_core table _ _ _ _ _ _ _ safe.1 step

private theorem value_origins (table : List FunctionClosure) (values : List Wasm.Value) :
 codeOrigins table (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ⟨trivial,ih⟩

private theorem origin_host (table : List FunctionClosure) (arity : Nat)
 (b : HostBindings) (action : BrowserAction) (c d : BrowserConfig)
 (origin : NativeOrigin table arity c.frame c.code) (step : BrowserStep b action c d) :
 NativeOrigin table arity d.frame d.code := by
 obtain ⟨address,initial,start,entry,path⟩ := origin
 exact ⟨address,initial,start,entry,ScopeTrace.host path step⟩

private theorem llfill_host_origins (table : List FunctionClosure) (b : HostBindings)
 (tf : FunctionType) (index : Nat) (args : List Wasm.Value) (s : StoreRecord)
 (world : HostWorld) (reply : HostReply) (response : BrowserResponse b tf index args s world reply)
 (hole : IrisWasm.Llholed)
 (safe : codeOrigins table (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])) :
 codeOrigins table (IrisWasm.llfill hole (vToEList reply.values)) := by
 induction hole with
 | base pre post =>
  simpa [IrisWasm.llfill,code_append,value_origins] using
   (code_append table _ _).mpr ⟨value_origins table reply.values,(code_append table _ _).mp safe |>.2⟩
 | label pre arity continuation hole post ih =>
  have parts : codeOrigins table continuation ∧
   codeOrigins table (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧
   codeOrigins table post := by
   simpa [IrisWasm.llfill,code_append,value_origins,codeOrigins,instructionOrigins,and_assoc] using safe
  simpa [IrisWasm.llfill,code_append,value_origins,codeOrigins,instructionOrigins,and_assoc] using
   And.intro parts.1 (And.intro (ih parts.2.1) parts.2.2)
 | «local» pre arity frame hole post ih =>
  have parts : NativeOrigin table arity frame (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧
   codeOrigins table (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) ∧ codeOrigins table post := by
   simpa [IrisWasm.llfill,code_append,value_origins,codeOrigins,instructionOrigins,and_assoc] using safe
  have pending : IrisWasm.toVal (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args])=
   some (.callHostV tf (.hostfuncidx index) args hole) := by
   simpa only [IrisWasm.ofVal] using (IrisWasm.to_of_val (.callHostV tf (.hostfuncidx index) args hole))
  have actualStep : BrowserStep b (.host tf index args reply.store reply.values)
   ⟨s,frame,IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args],world⟩
   ⟨reply.store,frame,IrisWasm.llfill hole (vToEList reply.values),reply.world⟩ := .host pending response
  have nextOrigin := origin_host table arity b _ _ _ parts.1 actualStep
  simpa [IrisWasm.llfill,code_append,value_origins,codeOrigins,instructionOrigins,and_assoc] using
   And.intro nextOrigin (And.intro (ih parts.2.1) parts.2.2)

/-- Actual typed host resumption retains each nested frame's origin and appends
its projected real step. The exact saved hole, not an arbitrary reply, is used. -/
theorem browser_step_origins (b : HostBindings) (action : BrowserAction)
 (c d : BrowserConfig) (step : BrowserStep b action c d) (table : List FunctionClosure)
 (fixed : c.store.funcs=table) (safe : codeOrigins table c.code) : codeOrigins table d.code := by
 cases step with
 | internal native => exact reduce_origins _ _ _ _ _ _ native table fixed safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
   IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
  have full : codeOrigins table (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by
   rw [source];exact safe
  exact llfill_host_origins table b tf index args store world reply response hole full

/-- Every actual finite Core/host prefix preserves native-entry and frame/code
projection histories. No count/capacity or successful-callee premise is added. -/
theorem browser_run_origins (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 ∀ table, initial.store.funcs=table → codeOrigins table initial.code → codeOrigins table final.code := by
 induction run with
 | refl c => intro table fixed safe;exact safe
 | @tail acts action c d e path step ih =>
  intro table fixed safe
  have current := ih table fixed safe
  have same := StoreFunctionFrames.browser_run_funcs b acts c d path
  exact browser_step_origins b action d e step table (same.trans fixed) current

/-- Every surviving local frame at every actual initialized-call prefix has a
concrete native-entry witness and a frame/code projection history. Histories
record actual steps; numerical store/world correlations still require proof. -/
theorem initialized_run_origins (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 codeOrigins RepairedInitialization.allocated.funcs current.code := by
 apply browser_run_origins b actions _ current run
 · exact (RepairedReader.BrowserWarmup.restored_state options).funcs
 · simpa [code_append,codeOrigins,instructionOrigins] using value_origins RepairedInitialization.allocated.funcs args

/-- A projected scope history preserves direct count-write absence. This
uses every recorded real Core/typed-host step, not unconditional determinism. -/
theorem trace_free {initial final : Frame} {code next : List AdministrativeInstruction}
 (trace : ScopeTrace initial code final next) :
 NativeScopeWrites.codeFree code → NativeScopeWrites.codeFree next := by
 induction trace with
 | refl => intro free;exact free
 | core path step ih => intro free;exact NativeScopeWrites.reduce_free _ _ _ _ _ _ step (ih free)
 | host path step ih => intro free;exact NativeScopeWrites.browser_step_free _ _ _ _ step (ih free)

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
 (entry : NativeEntry RepairedInitialization.allocated.funcs address arity frame code)
 (writes : ¬NativeScopeWrites.codeFree code) : address=12 ∨ address=16 := by
 cases entry with
 | @native store caller args owner tf locals body fixed lookup step shape =>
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

/-- Every direct count-writing local scope with the proved initialized native
origin has entry address12 or16. Entry/code projection history is retained;
this does not prove numerical count/saved-mark or store/world correlation. -/
theorem origin_writer (arity : Nat) (frame : Frame) (code : List AdministrativeInstruction)
 (origin : NativeOrigin RepairedInitialization.allocated.funcs arity frame code)
 (writes : ¬NativeScopeWrites.codeFree code) :
 ∃ address initial start, NativeEntry RepairedInitialization.allocated.funcs address arity initial start ∧
  ScopeTrace initial start frame code ∧ (address=12 ∨ address=16) := by
 obtain ⟨address,initial,start,entry,path⟩ := origin
 have initialWrites : ¬NativeScopeWrites.codeFree start := fun free => writes (trace_free path free)
 exact ⟨address,initial,start,entry,path,entry_writer address arity initial start entry initialWrites⟩

/-- A real logical count-write leaf with labels but no local-frame descent. -/
inductive DirectCountWrite (s out : StoreRecord) : Frame → List AdministrativeInstruction →
 Frame → List AdministrativeInstruction → Prop where
 | write {frame : Frame} {value : Wasm.Value}
   (computed : supdateGlob s frame.inst 1 value=some out) :
   DirectCountWrite s out frame [.basic (.const value),.basic (.setGlobal 1)] frame []
 | context {frame after : Frame} {depth : Nat} {hole : Lholed}
   {code whole next final : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (refilled : LfilledInd depth hole next final)
   (inner : DirectCountWrite s out frame code after next) : DirectCountWrite s out frame whole after final

/-- The innermost native local scope of the actual count-write reduction,
retaining the real direct leaf, source/result contexts and native origin. -/
inductive OwnedCountWrite (table : List FunctionClosure) (s out : StoreRecord) :
 Frame → List AdministrativeInstruction → Frame → List AdministrativeInstruction → Prop where
 | scope {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (origin : NativeOrigin table arity frame code) (direct : DirectCountWrite s out frame code after next) :
   OwnedCountWrite table s out caller [.local arity frame code] caller [.local arity after next]
 | context {frame after : Frame} {depth : Nat} {hole : Lholed}
   {code whole next final : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (refilled : LfilledInd depth hole next final)
   (inner : OwnedCountWrite table s out frame code after next) : OwnedCountWrite table s out frame whole after final
 | child {arity : Nat} {frame after caller : Frame} {code next : List AdministrativeInstruction}
   (inner : OwnedCountWrite table s out frame code after next) :
   OwnedCountWrite table s out caller [.local arity frame code] caller [.local arity after next]

private theorem update_mapped (s out : StoreRecord) (owner : Instance) (index : Nat)
    (value : Wasm.Value) (computed : supdateGlob s owner index value=some out) :
    ResolvedGlobalIndices.MappedUpdate s out owner index := by
  cases binding : owner.globs[index]? with
  | none => simp [supdateGlob,sglobInd,optionBind,binding] at computed
  | some address =>
    cases found : s.globals[address]? with
    | none => simp [supdateGlob,sglobInd,optionBind,binding,supdateGlobS,found] at computed
    | some old =>
      have actual := global_write_success s owner index address old value binding found
      rw [actual] at computed
      simp only [Option.some.injEq] at computed
      subst out
      exact ⟨address,old,value,binding,found,rfl⟩

private theorem count_index (index : Nat) (binding : RepairedInitialization.inst.globs[index]?=some 1) :
    index=1 := by
  have mapping : RepairedInitialization.inst.globs=List.range 12 := by rfl
  rw [mapping] at binding
  have bounded : index<12 := by
    by_cases bounded : index<12
    · exact bounded
    · have missing := List.getElem?_eq_none (l:=List.range 12) (i:=index) (by simpa using Nat.le_of_not_gt bounded)
      rw [binding] at missing
      contradiction
  exact Option.some.inj ((List.getElem?_range bounded).symm.trans binding)

private theorem frame_projection (owner : Instance) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : CallFrameInstances.codeFrames owner whole) : CallFrameInstances.codeFrames owner code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : CallFrameInstances.codeFrames owner pre ∧ CallFrameInstances.codeFrames owner code ∧ CallFrameInstances.codeFrames owner post := by
      simpa [CallFrameInstances.code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : CallFrameInstances.codeFrames owner pre ∧ CallFrameInstances.codeFrames owner continuation ∧
        CallFrameInstances.codeFrames owner inner ∧ CallFrameInstances.codeFrames owner post := by
      simpa [CallFrameInstances.code_append,CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames,and_assoc] using safe
    exact ih parts.2.2.1


private theorem free_projection {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : NativeScopeWrites.codeFree whole) : NativeScopeWrites.codeFree code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : NativeScopeWrites.codeFree pre ∧ NativeScopeWrites.codeFree code ∧ NativeScopeWrites.codeFree post := by
      simpa [NativeScopeWrites.code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : NativeScopeWrites.codeFree pre ∧ NativeScopeWrites.codeFree continuation ∧
        NativeScopeWrites.codeFree inner ∧ NativeScopeWrites.codeFree post := by
      simpa [NativeScopeWrites.code_append,NativeScopeWrites.codeFree,NativeScopeWrites.instructionFree,and_assoc] using safe
    exact ih parts.2.2.1

private theorem noncount_preserves (s out : StoreRecord) (index : Nat) (value : Wasm.Value)
 (computed : supdateGlob s RepairedInitialization.inst index value=some out) (other : index≠1) :
 out.globals[1]?=s.globals[1]? := by
 obtain ⟨address,old,value,binding,found,shape⟩ := update_mapped s out RepairedInitialization.inst index value computed
 have different : address≠1 := by
  intro equal
  rw [equal] at binding
  exact other (count_index index binding)
 rw [shape]
 exact List.getElem?_set_ne different

/-- Every real Core physical count change is a direct logical1 write or has
the exact innermost native local scope. Existing instances/maps and origins are
used; no numerical count/capacity or successful-callee premise is added. -/
theorem reduce_count_write (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 f.inst=RepairedInitialization.inst → CallFrameInstances.codeFrames RepairedInitialization.inst code →
 codeOrigins RepairedInitialization.allocated.funcs code → out.globals[1]?≠s.globals[1]? →
 DirectCountWrite s out f code after next ∨ OwnedCountWrite RepairedInitialization.allocated.funcs s out f code after next := by
 induction step <;> intro currentInst frames origins changed
 all_goals try exact False.elim (changed rfl)
 case setGlobal store frame index value updated computed =>
  have logical : index=1 := by
   by_cases same : index=1
   · exact same
   · have actual := computed
     rw [currentInst] at actual
     exact False.elim (changed (noncount_preserves store updated index value actual same))
  subst index
  exact Or.inl (.write computed)
 case label store frame inner whole nextStore nextFrame next final depth hole step filled refilled ih =>
  have source := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  have result := (lfilled_Ind_Equivalent _ _ _ _).mp refilled
  rcases ih currentInst (frame_projection RepairedInitialization.inst source frames)
    (filled_projection RepairedInitialization.allocated.funcs source origins) changed with direct | owned
  · exact Or.inl (.context source result direct)
  · exact Or.inr (.context source result owned)
 case «local» store frame inner nextStore nextFrame next arity caller step ih =>
  have frameParts : frame.inst=RepairedInitialization.inst ∧ CallFrameInstances.codeFrames RepairedInitialization.inst inner := by
   simpa [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames] using frames
  have originParts : NativeOrigin RepairedInitialization.allocated.funcs arity frame inner ∧
    codeOrigins RepairedInitialization.allocated.funcs inner := by
   simpa [codeOrigins,instructionOrigins] using origins
  rcases ih frameParts.1 frameParts.2 originParts.2 changed with direct | owned
  · exact Or.inr (.scope originParts.1 direct)
  · exact Or.inr (.child owned)

/-- A direct count-write leaf makes its enclosing scope non-free, including
both label body/continuation projections. Child scopes are not confused with it. -/
theorem direct_nonfree {s out : StoreRecord} {frame after : Frame}
 {code next : List AdministrativeInstruction} (direct : DirectCountWrite s out frame code after next) :
 ¬NativeScopeWrites.codeFree code := by
 induction direct with
 | write computed => simp [NativeScopeWrites.codeFree,NativeScopeWrites.instructionFree,CountGlobalWrites.instructionWrites]
 | context filled refilled inner ih => intro free;exact ih (free_projection filled free)

/-- Each innermost owned count-write supplies its actual direct leaf, entry and
projection history at native address12 or16; outer writing syntax is irrelevant. -/
theorem owned_writer {s out : StoreRecord} {frame after : Frame}
 {code next : List AdministrativeInstruction}
 (owned : OwnedCountWrite RepairedInitialization.allocated.funcs s out frame code after next) :
 ∃ arity innerFrame innerCode innerAfter innerNext address initial start,
 NativeEntry RepairedInitialization.allocated.funcs address arity initial start ∧
 ScopeTrace initial start innerFrame innerCode ∧ DirectCountWrite s out innerFrame innerCode innerAfter innerNext ∧
 (address=12 ∨ address=16) := by
 induction owned with
 | @scope arity innerFrame innerAfter caller innerCode innerNext origin direct =>
  obtain ⟨address,initial,start,entry,path,writer⟩ := origin_writer arity innerFrame innerCode origin (direct_nonfree direct)
  exact ⟨arity,innerFrame,innerCode,innerAfter,innerNext,address,initial,start,entry,path,direct,writer⟩
 | context filled refilled inner ih => exact ih
 | child inner ih => exact ih

/-- After any actual initialized-call prefix, every count-changing browser step
has an exact innermost native writing scope. Imported hosts preserve globals. -/
theorem initialized_count_write (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (actions : List BrowserAction) (current final : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 OwnedCountWrite RepairedInitialization.allocated.funcs current.store final.store current.frame current.code final.frame final.code := by
 have frames := CallFrameInstances.initialized_run_frames options b caller world index args callerInst actions current run
 have origins := initialized_run_origins options b caller world index args actions current run
 have enclosingFree := NativeScopeWrites.initialized_run_free options b caller world index args actions current run
 cases step with
 | internal native =>
  rcases reduce_count_write _ _ _ _ _ _ native frames.1 frames.2 origins changed with direct | owned
  · exact False.elim (direct_nonfree direct enclosingFree)
  · exact owned
 | @host store frame code world tf index args hole reply pending response =>
  have outcome : browserOutcome b index args store world=some (.normal reply) := by
   unfold browserOutcome;rw [response.2]
  have unchanged := SignedHost.browser_outcome_globals b index args store world (.normal reply) outcome
  exact False.elim (changed (congrArg (fun globals => globals[1]?) unchanged))

/-- Every actual count-changing step at an initialized-call prefix writes in
an innermost scope with concrete native entry12/16, frame/code history and the
actual direct logical1 reduction. Numeric count/mark and store/world histories
are separate obligations, not added hypotheses. -/
theorem initialized_count_writer (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (actions : List BrowserAction) (current final : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 ∃ arity innerFrame innerCode innerAfter innerNext address initial start,
 NativeEntry RepairedInitialization.allocated.funcs address arity initial start ∧
 ScopeTrace initial start innerFrame innerCode ∧ DirectCountWrite current.store final.store innerFrame innerCode innerAfter innerNext ∧
 (address=12 ∨ address=16) :=
 owned_writer (initialized_count_write options b caller world index args callerInst actions current final run action step changed)

end SectorLisp.WasmBridge.NativeFrameOrigins
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.code_append
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.simple_origins
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.reduce_origins
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.browser_step_origins
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.browser_run_origins
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.initialized_run_origins
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.trace_free
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.origin_writer
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.reduce_count_write
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.direct_nonfree
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.owned_writer
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.initialized_count_write
#print axioms SectorLisp.WasmBridge.NativeFrameOrigins.initialized_count_writer
