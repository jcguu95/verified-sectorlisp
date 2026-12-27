import SectorLispWasm.ReachableNativeWriters

namespace SectorLisp.WasmBridge.CallFrameInstances
open Wasm

mutual
  def instructionFrames (owner : Instance) : AdministrativeInstruction → Prop
    | .label _ continuation body => codeFrames owner continuation ∧ codeFrames owner body
    | .local _ frame body => frame.inst=owner ∧ codeFrames owner body
    | _ => True
  def codeFrames (owner : Instance) : List AdministrativeInstruction → Prop
    | [] => True
    | first::rest => instructionFrames owner first ∧ codeFrames owner rest
end

@[simp] theorem code_append (owner : Instance) (left right : List AdministrativeInstruction) :
    codeFrames owner (left++right) ↔ codeFrames owner left ∧ codeFrames owner right := by
  induction left with
  | nil => simp [codeFrames]
  | cons first rest ih => simp [codeFrames,ih,and_assoc]

private theorem basic_frames (owner : Instance) (body : Wasm.Expr) : codeFrames owner (toEList body) := by
  induction body with
  | nil => trivial
  | cons first rest ih => exact ⟨trivial,ih⟩

private theorem const_instruction (owner : Instance) (instruction : AdministrativeInstruction)
    (constant : isConst instruction=true) : instructionFrames owner instruction := by
  cases instruction <;> simp_all [instructionFrames,isConst]

private theorem const_frames (owner : Instance) (code : List AdministrativeInstruction)
    (constant : constList code=true) : codeFrames owner code := by
  induction code with
  | nil => trivial
  | cons first rest ih =>
    have split : isConst first=true ∧ constList rest=true := by
      simpa [constList,List.all_cons] using constant
    exact ⟨const_instruction owner first split.1,ih split.2⟩

/-- Every Core step preserves the current frame's instance. Local-frame
activation is tracked separately in codeFrames. -/
theorem reduce_frame_instance (s out : StoreRecord) (f after : Frame)
    (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
    after.inst=f.inst := by
  induction step <;> try rfl
  case setLocal before after index value store same room locals => exact same
  case label step before after ih => exact ih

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

private theorem filled_replace (owner : Instance) {depth : Nat} {hole : Lholed}
    {code whole : List AdministrativeInstruction} (filled : LfilledInd depth hole code whole)
    (safe : codeFrames owner whole) {next final : List AdministrativeInstruction}
    (refilled : LfilledInd depth hole next final) (nextSafe : codeFrames owner next) :
    codeFrames owner final := by
  induction filled generalizing next final with
  | lfilledBase pre code post constant =>
    have parts : codeFrames owner pre ∧ codeFrames owner code ∧ codeFrames owner post := by
      simpa [code_append,and_assoc] using safe
    cases refilled
    exact (code_append owner _ _).mpr ⟨(code_append owner _ _).mpr ⟨parts.1,nextSafe⟩,parts.2.2⟩
  | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
    have parts : codeFrames owner pre ∧ codeFrames owner continuation ∧
        codeFrames owner inner ∧ codeFrames owner post := by
      simpa [code_append,codeFrames,instructionFrames,and_assoc] using safe
    cases refilled with
    | lfilledRec depth pre arity continuation hole post next innerNext constant refilled =>
      have innerSafe := ih parts.2.2.1 refilled nextSafe
      exact (code_append owner _ _).mpr ⟨(code_append owner _ _).mpr
        ⟨parts.1,⟨⟨parts.2.1,innerSafe⟩,trivial⟩⟩,parts.2.2.2⟩

/-- All pure instruction reductions preserve every nested local-frame instance. -/
theorem simple_frames (owner : Instance) (code next : List AdministrativeInstruction)
    (step : ReduceSimple code next) (safe : codeFrames owner code) : codeFrames owner next := by
  cases step <;> simp_all [codeFrames,instructionFrames,code_append]
  all_goals apply const_frames <;> assumption

private theorem native_owner (owner : Instance) (s : StoreRecord)
    (fixed : ReachableNativeWriters.nativeInstances s.funcs owner=true)
    (address : Nat) (actual : Instance) (tf : FunctionType) (locals : List ValueType) (body : Wasm.Expr)
    (lookup : s.funcs[address]?=some (.funcNative actual tf locals body)) : actual=owner := by
  have all : s.funcs.all (ReachableNativeWriters.nativeAt owner)=true := fixed
  have property := List.all_eq_true.mp all (.funcNative actual tf locals body) (List.mem_of_getElem? lookup)
  simpa [ReachableNativeWriters.nativeAt] using property

/-- Every native step preserves all nested local-frame instances when the
actual closure table is fixed at that instance. All native contexts and both
memory-growth branches are covered. -/
theorem reduce_code_frames (s out : StoreRecord) (f after : Frame)
    (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
    ∀ owner, ReachableNativeWriters.nativeInstances s.funcs owner=true →
      f.inst=owner → codeFrames owner code → codeFrames owner next := by
  induction step <;> intro owner instances ownerEq safe
  case simple step => exact simple_frames owner _ _ step safe
  all_goals try simp_all [codeFrames,instructionFrames,code_append,basic_frames]
  case invokeNative cl t1s ts vcs n k zs actual lookup closure values vn tk nt mt zero frameInst frameLocs =>
    exact native_owner owner _ instances _ _ _ _ _ lookup
  case label step filled refilled ih =>
    have innerSafe := filled_projection owner ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe
    have nextSafe := ih owner instances rfl innerSafe
    exact filled_replace owner ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe
      ((lfilled_Ind_Equivalent _ _ _ _).mp refilled) nextSafe
  case «local» step ih =>
    exact (reduce_frame_instance _ _ _ _ _ _ step).trans safe.1

private theorem value_frames (owner : Instance) (values : List Wasm.Value) :
    codeFrames owner (vToEList values) := by
  induction values with
  | nil => trivial
  | cons first rest ih => exact ⟨trivial,ih⟩

private theorem llfill_replace (owner : Instance) (hole : IrisWasm.Llholed)
    (code next : List AdministrativeInstruction)
    (safe : codeFrames owner (IrisWasm.llfill hole code)) (nextSafe : codeFrames owner next) :
    codeFrames owner (IrisWasm.llfill hole next) := by
  induction hole with
  | base pre post =>
    simpa [IrisWasm.llfill,code_append,value_frames] using And.intro nextSafe
      ((code_append owner _ _).mp safe).2
  | label pre arity continuation hole post ih =>
    have parts : codeFrames owner continuation ∧ codeFrames owner (IrisWasm.llfill hole code) ∧
        codeFrames owner post := by
      simpa [IrisWasm.llfill,code_append,value_frames,codeFrames,instructionFrames,and_assoc] using safe
    simpa [IrisWasm.llfill,code_append,value_frames,codeFrames,instructionFrames,and_assoc] using
      And.intro parts.1 (And.intro (ih parts.2.1) parts.2.2)
  | «local» pre arity frame hole post ih =>
    have parts : frame.inst=owner ∧ codeFrames owner (IrisWasm.llfill hole code) ∧ codeFrames owner post := by
      simpa [IrisWasm.llfill,code_append,value_frames,codeFrames,instructionFrames,and_assoc] using safe
    simpa [IrisWasm.llfill,code_append,value_frames,codeFrames,instructionFrames,and_assoc] using
      And.intro parts.1 (And.intro (ih parts.2.1) parts.2.2)

/-- Every real browser step preserves the current and all nested local-frame
instances, including exact typed host resumption through its saved context. -/
theorem browser_step_frames (b : HostBindings) (action : BrowserAction)
    (c d : BrowserConfig) (step : BrowserStep b action c d) :
    ∀ owner, ReachableNativeWriters.nativeInstances c.store.funcs owner=true →
      c.frame.inst=owner → codeFrames owner c.code →
      d.frame.inst=owner ∧ codeFrames owner d.code := by
  intro owner instances ownerEq safe
  cases step with
  | internal native =>
    exact ⟨(reduce_frame_instance _ _ _ _ _ _ native).trans ownerEq,
      reduce_code_frames _ _ _ _ _ _ native owner instances ownerEq safe⟩
  | @host store frame code world tf index args hole reply pending response =>
    have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
      IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
    have full : codeFrames owner (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by
      rw [source]
      exact safe
    exact ⟨ownerEq,llfill_replace owner hole _ _ full (value_frames owner reply.values)⟩

/-- All current and nested frame instances remain fixed through every actual
finite Core/host prefix, not only successful completed native calls. -/
theorem browser_run_frames (b : HostBindings) (actions : List BrowserAction)
    (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
    ∀ owner, ReachableNativeWriters.nativeInstances initial.store.funcs owner=true →
      initial.frame.inst=owner → codeFrames owner initial.code →
      final.frame.inst=owner ∧ codeFrames owner final.code := by
  induction run with
  | refl c => intro owner instances ownerEq safe; exact ⟨ownerEq,safe⟩
  | @tail acts action c d e path step ih =>
    intro owner instances ownerEq safe
    have previous := ih owner instances ownerEq safe
    have same := StoreFunctionFrames.browser_run_funcs b acts c d path
    have currentFixed : ReachableNativeWriters.nativeInstances d.store.funcs owner=true := by
      rw [same]
      exact instances
    exact browser_step_frames b action d e step owner currentFixed previous.1 previous.2

/-- Actual initialized calls have the current and every nested frame at the
exact initialized instance/maps throughout every finite prefix. -/
theorem initialized_run_frames (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
    (callerInst : caller.inst=RepairedInitialization.inst)
    (actions : List BrowserAction) (current : BrowserConfig)
    (run : BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
    current.frame.inst=RepairedInitialization.inst ∧ codeFrames RepairedInitialization.inst current.code := by
  have fixed : ReachableNativeWriters.nativeInstances
      (RepairedReader.BrowserWarmup.restored options).funcs RepairedInitialization.inst=true := by
    rw [(RepairedReader.BrowserWarmup.restored_state options).funcs]
    exact ReachableNativeWriters.allocated_instances
  have initialSafe : codeFrames RepairedInitialization.inst (vToEList args++[.basic (.call index)]) := by
    simpa [code_append,codeFrames,instructionFrames] using value_frames RepairedInitialization.inst args
  exact browser_run_frames b actions _ current run RepairedInitialization.inst fixed callerInst initialSafe

end SectorLisp.WasmBridge.CallFrameInstances
#print axioms SectorLisp.WasmBridge.CallFrameInstances.code_append
#print axioms SectorLisp.WasmBridge.CallFrameInstances.reduce_frame_instance
#print axioms SectorLisp.WasmBridge.CallFrameInstances.simple_frames

#print axioms SectorLisp.WasmBridge.CallFrameInstances.reduce_code_frames

#print axioms SectorLisp.WasmBridge.CallFrameInstances.browser_step_frames
#print axioms SectorLisp.WasmBridge.CallFrameInstances.browser_run_frames
#print axioms SectorLisp.WasmBridge.CallFrameInstances.initialized_run_frames
