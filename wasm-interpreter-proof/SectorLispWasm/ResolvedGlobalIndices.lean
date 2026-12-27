import SectorLispWasm.CallFrameInstances

namespace SectorLisp.WasmBridge.ResolvedGlobalIndices
open Wasm CallFrameInstances

def MappedUpdate (s out : StoreRecord) (owner : Instance) (index : Nat) : Prop :=
  ∃ address old value, owner.globs[index]?=some address ∧ s.globals[address]?=some old ∧
    out.globals=s.globals.set address {old with val := value}

private theorem update_mapped (s out : StoreRecord) (owner : Instance) (index : Nat)
    (value : Wasm.Value) (computed : supdateGlob s owner index value=some out) :
    MappedUpdate s out owner index := by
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

private theorem filled_projection (owner : Instance) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeFrames owner whole) : codeFrames owner code := by
  induction filled with
  | lfilledBase pre code post constant =>
    have parts : codeFrames owner pre ∧ codeFrames owner code ∧ codeFrames owner post := by
      simpa [code_append,and_assoc] using safe
    exact parts.2.1
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeFrames owner pre ∧ codeFrames owner continuation ∧
        codeFrames owner inner ∧ codeFrames owner post := by
      simpa [code_append,codeFrames,instructionFrames,and_assoc] using safe
    exact ih parts.2.2.1


/-- Every actual Core global replacement uses the common current/nested-frame
instance's logical-to-physical map. Nested local frames are not discarded. -/
theorem reduce_updates (s out : StoreRecord) (f after : Frame)
    (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
    ∀ owner, f.inst=owner → codeFrames owner code →
      out.globals=s.globals ∨ ∃ index, MappedUpdate s out owner index := by
  induction step <;> intro owner ownerEq safe <;> try exact Or.inl rfl
  case setGlobal s f index value out computed =>
    rw [ownerEq] at computed
    exact Or.inr ⟨index,update_mapped s out owner index value computed⟩
  case label step filled refilled ih =>
    exact ih owner ownerEq (filled_projection owner ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe)
  case «local» step ih =>
    simp only [codeFrames,instructionFrames,and_true] at safe
    exact ih owner safe.1 safe.2

/-- Every actual browser step either preserves globals or performs a logical
update through the exact common frame instance; imported hosts preserve them. -/
theorem browser_updates (b : HostBindings) (action : BrowserAction)
    (c d : BrowserConfig) (step : BrowserStep b action c d) (owner : Instance)
    (ownerEq : c.frame.inst=owner) (safe : codeFrames owner c.code) :
    d.store.globals=c.store.globals ∨ ∃ index, MappedUpdate c.store d.store owner index := by
  cases step with
  | internal native => exact reduce_updates _ _ _ _ _ _ native owner ownerEq safe
  | @host store frame code world tf index args hole reply pending response =>
    have outcome : browserOutcome b index args store world=some (.normal reply) := by
      unfold browserOutcome
      rw [response.2]
    exact Or.inl (SignedHost.browser_outcome_globals b index args store world (.normal reply) outcome)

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

/-- Every changed physical count slot at a real initialized-call prefix is a
logical global1 update in the exact initialized instance. This does not yet
identify its native owner/program counter or bound the new count value. -/
theorem initialized_count_update (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
    (callerInst : caller.inst=RepairedInitialization.inst)
    (actions : List BrowserAction) (current final : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current)
    (action : BrowserAction) (step : BrowserStep b action current final)
    (changed : final.store.globals[1]?≠current.store.globals[1]?) :
    MappedUpdate current.store final.store RepairedInitialization.inst 1 := by
  have frames := initialized_run_frames options b caller world index args callerInst actions current run
  rcases browser_updates b action current final step RepairedInitialization.inst frames.1 frames.2 with unchanged | updated
  · exact False.elim (changed (congrArg (fun globals => globals[1]?) unchanged))
  · obtain ⟨logical,address,old,value,binding,found,shape⟩ := updated
    have addressEq : address=1 := by
      by_cases same : address=1
      · exact same
      · have equal : final.store.globals[1]?=current.store.globals[1]? := by
          rw [shape]
          exact List.getElem?_set_ne same
        exact False.elim (changed equal)
    subst address
    have logicalEq := count_index logical binding
    subst logical
    exact ⟨1,old,value,binding,found,shape⟩

end SectorLisp.WasmBridge.ResolvedGlobalIndices
#print axioms SectorLisp.WasmBridge.ResolvedGlobalIndices.reduce_updates
#print axioms SectorLisp.WasmBridge.ResolvedGlobalIndices.browser_updates
#print axioms SectorLisp.WasmBridge.ResolvedGlobalIndices.initialized_count_update
