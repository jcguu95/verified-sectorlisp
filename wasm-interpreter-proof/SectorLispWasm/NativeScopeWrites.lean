import SectorLispWasm.ResolvedGlobalIndices

namespace SectorLisp.WasmBridge.NativeScopeWrites
open Wasm
mutual
 def instructionFree : AdministrativeInstruction → Prop
  | .basic instruction => CountGlobalWrites.instructionWrites 1 instruction=false
  | .label _ continuation body => codeFree continuation ∧ codeFree body
  | .local _ _ _ => True
  | _ => True
 def codeFree : List AdministrativeInstruction → Prop
  | [] => True
  | first::rest => instructionFree first ∧ codeFree rest
end
@[simp] theorem code_append (left right : List AdministrativeInstruction) :
 codeFree (left++right) ↔ codeFree left ∧ codeFree right := by
 induction left with
 | nil => simp [codeFree]
 | cons first rest ih => simp [codeFree,ih,and_assoc]

private theorem basic_free (body : Wasm.Expr) :
 codeFree (toEList body) ↔ CountGlobalWrites.expressionWrites 1 body=false := by
 induction body with
 | nil => simp [codeFree,toEList,CountGlobalWrites.expressionWrites]
 | cons first rest ih =>
  change (CountGlobalWrites.instructionWrites 1 first=false ∧ codeFree (toEList rest)) ↔ _
  simp [CountGlobalWrites.expressionWrites,ih]

private theorem const_instruction (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : instructionFree instruction := by
 cases instruction <;> simp_all [instructionFree,isConst]
 case basic instruction => cases instruction <;> simp_all [CountGlobalWrites.instructionWrites]

private theorem const_free (code : List AdministrativeInstruction)
 (constant : constList code=true) : codeFree code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  exact ⟨const_instruction first split.1,ih split.2⟩

private theorem filled_projection {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeFree whole) : codeFree code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : codeFree pre ∧ codeFree code ∧ codeFree post := by
      simpa [code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeFree pre ∧ codeFree continuation ∧
        codeFree inner ∧ codeFree post := by
      simpa [code_append,codeFree,instructionFree,and_assoc] using safe
    exact ih parts.2.2.1

private theorem filled_replace {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeFree whole) {next final : List AdministrativeInstruction}
    (refilled : LfilledInd depth hole next final) (nextSafe : codeFree next) :
    codeFree final := by
  induction filled generalizing next final with
  | lfilledBase pre code post constant =>
    have parts : codeFree pre ∧ codeFree code ∧ codeFree post := by
      simpa [code_append,and_assoc] using safe
    cases refilled
    exact (code_append _ _).mpr ⟨(code_append _ _).mpr ⟨parts.1,nextSafe⟩,parts.2.2⟩
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeFree pre ∧ codeFree continuation ∧
        codeFree inner ∧ codeFree post := by
      simpa [code_append,codeFree,instructionFree,and_assoc] using safe
    cases refilled with
    | lfilledRec depth pre arity continuation hole post next innerNext constant refilled =>
      have innerSafe := ih parts.2.2.1 refilled nextSafe
      exact (code_append _ _).mpr ⟨(code_append _ _).mpr
        ⟨parts.1,⟨⟨parts.2.1,innerSafe⟩,trivial⟩⟩,parts.2.2.2⟩


/-- Pure reductions do not introduce a count write in the current native scope.
Child local frames are separate scopes; both label branches remain tracked. -/
theorem simple_free (code next : List AdministrativeInstruction)
 (step : ReduceSimple code next) (safe : codeFree code) : codeFree next := by
 cases step <;> simp_all [codeFree,instructionFree,code_append,CountGlobalWrites.instructionWrites]
 all_goals try apply const_free <;> assumption

/-- Every actual Core reduction preserves absence of direct count writes in
its current scope, including both memory growth branches and nested contexts. -/
theorem reduce_free (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 codeFree code → codeFree next := by
 induction step <;> intro safe
 case simple step => exact simple_free _ _ step safe
 all_goals try simp_all [codeFree,instructionFree,code_append,CountGlobalWrites.instructionWrites,basic_free]
 case label step filled refilled ih =>
  have innerSafe := filled_projection ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe
  exact filled_replace ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe
   ((lfilled_Ind_Equivalent _ _ _ _).mp refilled) (ih innerSafe)

private theorem value_free (values : List Wasm.Value) :
    codeFree (vToEList values) := by
  induction values with
  | nil => trivial
  | cons first rest ih => exact ⟨rfl,ih⟩

private theorem llfill_replace (hole : IrisWasm.Llholed)
    (code next : List AdministrativeInstruction)
    (safe : codeFree (IrisWasm.llfill hole code)) (nextSafe : codeFree next) :
    codeFree (IrisWasm.llfill hole next) := by
  induction hole with
  | base pre post =>
    simpa [IrisWasm.llfill,code_append,value_free] using And.intro nextSafe
      ((code_append _ _).mp safe).2
  | label pre arity continuation hole post ih =>
    have parts : codeFree continuation ∧ codeFree (IrisWasm.llfill hole code) ∧
        codeFree post := by
      simpa [IrisWasm.llfill,code_append,value_free,codeFree,instructionFree,and_assoc] using safe
    simpa [IrisWasm.llfill,code_append,value_free,codeFree,instructionFree,and_assoc] using
      And.intro parts.1 (And.intro (ih parts.2.1) parts.2.2)
  | «local» pre arity frame hole post ih =>
    simpa [IrisWasm.llfill,code_append,value_free,codeFree,instructionFree] using safe

/-- Real host resumption cannot introduce a direct count write in its caller
scope; the exact saved hole is recovered from the pending host instruction. -/
theorem browser_step_free (b : HostBindings) (action : BrowserAction)
 (c d : BrowserConfig) (step : BrowserStep b action c d) (safe : codeFree c.code) : codeFree d.code := by
 cases step with
 | internal native => exact reduce_free _ _ _ _ _ _ native safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
   IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
  have full : codeFree (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by
   rw [source];exact safe
  exact llfill_replace hole _ _ full (value_free reply.values)

/-- Absence of direct count writes in the initial scope survives every real
finite Core/host prefix, regardless of closure table or count/capacity bounds. -/
theorem browser_run_free (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 codeFree initial.code → codeFree final.code := by
 induction run with
 | refl c => intro safe;exact safe
 | @tail acts action c d e path step ih => intro safe;exact browser_step_free b action d e step (ih safe)

/-- An actual initialized call's enclosing scope never acquires a count write.
Writes must arise in a child native local scope, whose precise owner and numeric
invariant still need to be tracked. No successful-callee assumption is used. -/
theorem initialized_run_free (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 codeFree current.code := by
 apply browser_run_free b actions _ current run
 simpa [code_append,codeFree,instructionFree,CountGlobalWrites.instructionWrites] using value_free args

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

/-- A concrete count-changing Core step inside a local frame, possibly under
an exact native label context. This records actual steps, not a body profile. -/
inductive LocalCountWrite (s out : StoreRecord) : List AdministrativeInstruction → Prop where
 | child (arity : Nat) (frame after : Frame) (code next : List AdministrativeInstruction)
   (step : Reduce s frame code out after next)
   (changed : out.globals[1]?≠s.globals[1]?) : LocalCountWrite s out [.local arity frame code]
 | context {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
   (filled : LfilledInd depth hole code whole) (inner : LocalCountWrite s out code) :
   LocalCountWrite s out whole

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

/-- A physical count change in a count-free enclosing scope necessarily crosses
an actual local-frame step. All label/local contexts and Core alternatives are
included. Precise native address and value bounds are separate obligations. -/
theorem reduce_changed_local (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 f.inst=RepairedInitialization.inst → CallFrameInstances.codeFrames RepairedInitialization.inst code →
 codeFree code → out.globals[1]?≠s.globals[1]? → LocalCountWrite s out code := by
 induction step <;> intro currentInst frames free changed
 all_goals try exact False.elim (changed rfl)
 case setGlobal s f index value out computed =>
  have other : index≠1 := by
   intro equal
   subst index
   simp [codeFree,instructionFree,CountGlobalWrites.instructionWrites] at free
  rw [currentInst] at computed
  exact False.elim (changed (noncount_preserves s out index value computed other))
 case label step filled refilled ih =>
  have source := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  exact LocalCountWrite.context source
   (ih currentInst (frame_projection RepairedInitialization.inst source frames)
    (filled_projection source free) changed)
 case «local» step ih => exact LocalCountWrite.child _ _ _ _ _ step changed

/-- Count-changing browser steps in a free enclosing scope must be actual Core
local-frame steps; all computed imported host outcomes preserve globals. -/
theorem browser_changed_local (b : HostBindings) (action : BrowserAction)
 (c d : BrowserConfig) (step : BrowserStep b action c d)
 (currentInst : c.frame.inst=RepairedInitialization.inst)
 (frames : CallFrameInstances.codeFrames RepairedInitialization.inst c.code)
 (free : codeFree c.code) (changed : d.store.globals[1]?≠c.store.globals[1]?) :
 LocalCountWrite c.store d.store c.code := by
 cases step with
 | internal native => exact reduce_changed_local _ _ _ _ _ _ native currentInst frames free changed
 | @host store frame code world tf index args hole reply pending response =>
  have outcome : browserOutcome b index args store world=some (.normal reply) := by
   unfold browserOutcome;rw [response.2]
  have unchanged := SignedHost.browser_outcome_globals b index args store world (.normal reply) outcome
  exact False.elim (changed (congrArg (fun globals => globals[1]?) unchanged))

/-- At any real initialized-call prefix a changed physical count slot requires
an actual child local-frame reduction. Initial calls themselves contain no count
write; imported host resumption cannot introduce one. No numeric bound is assumed. -/
theorem initialized_changed_local (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst)
 (actions : List BrowserAction) (current final : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 LocalCountWrite current.store final.store current.code := by
 have frames := CallFrameInstances.initialized_run_frames options b caller world index args callerInst actions current run
 exact browser_changed_local b action current final step frames.1 frames.2
  (initialized_run_free options b caller world index args actions current run) changed

end SectorLisp.WasmBridge.NativeScopeWrites
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.code_append
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.simple_free
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.reduce_free
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.browser_step_free
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.browser_run_free
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.initialized_run_free
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.reduce_changed_local
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.browser_changed_local
#print axioms SectorLisp.WasmBridge.NativeScopeWrites.initialized_changed_local
