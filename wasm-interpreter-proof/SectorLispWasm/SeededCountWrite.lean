import SectorLispWasm.JournalCountWrite
namespace SectorLisp.WasmBridge.SeededCountWrite
open Wasm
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

/-- Every real count-changing Core step keeps its exact innermost journal origin. -/
theorem reduce_count_write (b : HostBindings) (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 ∀ records world, f.inst=RepairedInitialization.inst → CallFrameInstances.codeFrames RepairedInitialization.inst code →
 JournalFrameOrigins.codeOrigins b records RepairedInitialization.allocated.funcs s world code → out.globals[1]?≠s.globals[1]? →
 NativeFrameOrigins.DirectCountWrite s out f code after next ∨
 JournalCountWrite.OwnedJournalCountWrite b records RepairedInitialization.allocated.funcs s out world f code after next := by
 induction step <;> intro records world currentInst frames origins changed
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
  rcases ih records world currentInst (frame_projection RepairedInitialization.inst source frames)
    (filled_projection b records RepairedInitialization.allocated.funcs store world source origins) changed with direct | owned
  · exact Or.inl (.context source result direct)
  · exact Or.inr (.context source result owned)
 case «local» store frame inner nextStore nextFrame next arity caller step ih =>
  have frameParts : frame.inst=RepairedInitialization.inst ∧ CallFrameInstances.codeFrames RepairedInitialization.inst inner := by
   simpa [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames] using frames
  have originParts : JournalFrameOrigins.NativeOrigin b records RepairedInitialization.allocated.funcs store world arity frame inner ∧
    JournalFrameOrigins.codeOrigins b records RepairedInitialization.allocated.funcs store world inner := by
   simpa [JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins] using origins
  rcases ih records world frameParts.1 frameParts.2 originParts.2 changed with direct | owned
  · exact Or.inr (.scope originParts.1 direct)
  · exact Or.inr (.child owned)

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
private theorem values_free (args : List Wasm.Value) (code : List AdministrativeInstruction)
 (safe : NativeScopeWrites.codeFree code) : NativeScopeWrites.codeFree (vToEList args++code) := by
 induction args with
 | nil => exact safe
 | cons first rest ih => exact ⟨rfl,ih⟩

/-- Arbitrary seeded globals/memory retain the same innermost count-write leaf,
actual journal entry and all source/result contexts on every real prefix. -/
theorem seeded_owned_count_write (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs) (callerInst : caller.inst=RepairedInitialization.inst)
 (records : List JournalFrameOrigins.StepRecord) (current final : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 JournalCountWrite.OwnedJournalCountWrite b records RepairedInitialization.allocated.funcs current.store final.store current.world
  current.frame current.code final.frame final.code := by
 have run := JournalFrameOrigins.to_browser_run b records _ _ journal
 have instances : ReachableNativeWriters.nativeInstances store.funcs RepairedInitialization.inst=true := by
  rw [funcs];exact ReachableNativeWriters.allocated_instances
 have frames := CallFrameInstances.browser_run_frames b (records.map JournalFrameOrigins.StepRecord.action) _ current run
  RepairedInitialization.inst instances callerInst
  (values_frames args _ (by simp [CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames]))
 have origins := JournalFrameOrigins.journal_run_origins b records _ _ journal RepairedInitialization.allocated.funcs funcs
  (values_shape args _ (by simp [ActiveStackShape.codeShape,ActiveStackShape.instructionShape,ActiveStackShape.plain,isConst]))
  (values_origins b RepairedInitialization.allocated.funcs store world args _ (by simp [JournalFrameOrigins.codeOrigins,JournalFrameOrigins.instructionOrigins]))
 have free := NativeScopeWrites.browser_run_free b (records.map JournalFrameOrigins.StepRecord.action) _ current run
  (values_free args _ (by simp [NativeScopeWrites.codeFree,NativeScopeWrites.instructionFree,CountGlobalWrites.instructionWrites]))
 cases step with
 | internal native =>
  rcases reduce_count_write b _ _ _ _ _ _ native records _ frames.1 frames.2 origins changed with direct | owned
  · exact False.elim (NativeFrameOrigins.direct_nonfree direct free)
  · exact owned
 | @host store frame code world tf index args hole reply pending response =>
  have outcome : browserOutcome b index args store world=some (.normal reply) := by
   unfold browserOutcome;rw [response.2]
  have unchanged := SignedHost.browser_outcome_globals b index args store world (.normal reply) outcome
  exact False.elim (changed (congrArg (fun globals => globals[1]?) unchanged))

/-- The same actual seeded count-write scope has entry12/16, its historical
invoke slice, exact chronological journal split and stateful scope history. -/
theorem seeded_count_writer (b : HostBindings) (store : StoreRecord) (caller : Frame) (world : HostWorld)
 (index : Nat) (args : List Wasm.Value)
 (funcs : store.funcs=RepairedInitialization.allocated.funcs) (callerInst : caller.inst=RepairedInitialization.inst)
 (records : List JournalFrameOrigins.StepRecord) (current final : BrowserConfig)
 (journal : JournalFrameOrigins.JournalRun b records ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ current)
 (action : BrowserAction) (step : BrowserStep b action current final)
 (changed : final.store.globals[1]?≠current.store.globals[1]?) :
 ∃ arity innerFrame innerCode innerAfter innerNext record pre post address initialStore initialFrame start,
 records=pre++record::post ∧ JournalFrameOrigins.JournalRun b pre
  ⟨store,caller,vToEList args++[.basic (.call index)],world⟩ record.before ∧
 BrowserStep b record.action record.before record.after ∧ JournalFrameOrigins.JournalRun b post record.after current ∧
 StatefulFrameOrigins.NativeEntry RepairedInitialization.allocated.funcs address arity initialStore initialFrame start ∧
 JournalFrameOrigins.EntryObserved record address arity initialStore initialFrame start ∧
 (∃ actions, BrowserRun b actions ⟨initialStore,initialFrame,start,record.before.world⟩
  ⟨current.store,innerFrame,innerCode,current.world⟩) ∧
 NativeFrameOrigins.DirectCountWrite current.store final.store innerFrame innerCode innerAfter innerNext ∧
 (address=12 ∨ address=16) := by
 have owned := seeded_owned_count_write b store caller world index args funcs callerInst records current final journal action step changed
 obtain ⟨arity,innerFrame,innerCode,innerAfter,innerNext,record,address,initialStore,initialFrame,start,member,entry,located,path,direct,writer⟩ :=
  JournalCountWrite.owned_writer b records current.store final.store current.world current.frame final.frame current.code final.code owned
 obtain ⟨pre,post,equal,front,actual,back⟩ := JournalFrameOrigins.split_member b records _ current journal record member
 exact ⟨arity,innerFrame,innerCode,innerAfter,innerNext,record,pre,post,address,initialStore,initialFrame,start,equal,front,actual,back,entry,located,path,direct,writer⟩
end SectorLisp.WasmBridge.SeededCountWrite
#print axioms SectorLisp.WasmBridge.SeededCountWrite.reduce_count_write
#print axioms SectorLisp.WasmBridge.SeededCountWrite.seeded_owned_count_write
#print axioms SectorLisp.WasmBridge.SeededCountWrite.seeded_count_writer
