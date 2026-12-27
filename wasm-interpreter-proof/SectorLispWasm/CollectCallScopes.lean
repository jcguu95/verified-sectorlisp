import SectorLispWasm.JournalFrameOrigins
import SectorLispWasm.NativeCallerGraph
import SectorLispWasm.StoreTableFrames

namespace SectorLisp.WasmBridge.CollectCallScopes
open Wasm
mutual
 def instructionFree : AdministrativeInstruction → Prop
  | .basic instruction => NativeCallerGraph.instructionCalls 16 instruction=false
  | .label _ continuation body => codeFree continuation ∧ codeFree body
  | .local _ _ _ => True
  | .invoke address => address≠16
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
 codeFree (toEList body) ↔ NativeCallerGraph.expressionCalls 16 body=false := by
 induction body with
 | nil => simp [codeFree,toEList,NativeCallerGraph.expressionCalls]
 | cons first rest ih =>
  change (NativeCallerGraph.instructionCalls 16 first=false ∧ codeFree (toEList rest)) ↔ _
  simp [NativeCallerGraph.expressionCalls,ih]

private theorem const_instruction (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : instructionFree instruction := by
 cases instruction <;> simp_all [instructionFree,isConst]
 case basic instruction => cases instruction <;> simp_all [NativeCallerGraph.instructionCalls]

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


/-- Pure reductions do not introduce a direct call16/invoke16 in the current native scope.
Child local frames are separate scopes; both label branches remain tracked. -/
theorem simple_free (code next : List AdministrativeInstruction)
 (step : ReduceSimple code next) (safe : codeFree code) : codeFree next := by
 cases step <;> simp_all [codeFree,instructionFree,code_append,NativeCallerGraph.instructionCalls]
 all_goals try apply const_free <;> assumption

private theorem func_index (index address : Nat)
 (binding : RepairedInitialization.inst.funcs[index]?=some address) : index=address := by
 have mapping : RepairedInitialization.inst.funcs=List.range RepairedInitialization.inst.funcs.length := by
  decide +kernel
 rw [mapping] at binding
 have bounded : index<RepairedInitialization.inst.funcs.length := by
  by_cases bounded : index<RepairedInitialization.inst.funcs.length
  · exact bounded
  · have missing := List.getElem?_eq_none (l:=List.range RepairedInitialization.inst.funcs.length) (i:=index) (by simpa using Nat.le_of_not_gt bounded)
    rw [binding] at missing;contradiction
 exact Option.some.inj ((List.getElem?_range bounded).symm.trans binding)
private theorem stab_none (s : StoreRecord) (tables : s.tables=RepairedInitialization.allocated.tables)
 (frame : Frame) (slot : Nat) : stabAddr s frame slot=none := by
 unfold stabAddr
 cases tab : frame.inst.tab with
 | nil => rfl
 | cons table rest =>
  change stabIndex s table slot=none
  unfold stabIndex
  rw [tables]
  exact StoreTableFrames.allocated_stab_index table slot
private theorem frame_projection {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : CallFrameInstances.codeFrames RepairedInitialization.inst whole) :
 CallFrameInstances.codeFrames RepairedInitialization.inst code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have parts : CallFrameInstances.codeFrames RepairedInitialization.inst pre ∧
   CallFrameInstances.codeFrames RepairedInitialization.inst code ∧ CallFrameInstances.codeFrames RepairedInitialization.inst post := by
   simpa [CallFrameInstances.code_append,and_assoc] using safe
  exact parts.2.1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have parts : CallFrameInstances.codeFrames RepairedInitialization.inst pre ∧
   CallFrameInstances.codeFrames RepairedInitialization.inst continuation ∧
   CallFrameInstances.codeFrames RepairedInitialization.inst inner ∧ CallFrameInstances.codeFrames RepairedInitialization.inst post := by
   simpa [CallFrameInstances.code_append,CallFrameInstances.codeFrames,CallFrameInstances.instructionFrames,and_assoc] using safe
  exact ih parts.2.2.1

/-- Direct-call16/invoke16 absence is preserved in the current scope when real
initialized frame maps and actual empty tables exclude an indirect invocation. -/
theorem reduce_free (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 f.inst=RepairedInitialization.inst → CallFrameInstances.codeFrames RepairedInitialization.inst code →
 s.tables=RepairedInitialization.allocated.tables → codeFree code → codeFree next := by
 induction step <;> intro currentInst frames tables safe
 case simple step => exact simple_free _ _ step safe
 all_goals try simp_all [codeFree,instructionFree,code_append,NativeCallerGraph.instructionCalls,basic_free]
 all_goals try (apply const_free; assumption)
 case call store frame index address binding =>
  have actual : RepairedInitialization.inst.funcs[index]?=some address := by simpa using binding
  have equal := func_index index address actual
  subst address
  exact safe
 case callIndirectSuccess store frame index address closure slot binding lookup typeMatch =>
  have missing := stab_none store tables frame (Int.natOfUint slot)
  rw [missing] at binding;contradiction
 case label store frame inner whole nextStore nextFrame next final depth hole step filled refilled ih =>
  have source := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  have result := (lfilled_Ind_Equivalent _ _ _ _).mp refilled
  have innerSafe := filled_projection source safe
  have innerFrames := frame_projection source frames
  exact filled_replace source safe result (ih innerFrames innerSafe)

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

/-- Exact saved host resumptions preserve direct collect-call absence in the
caller scope; replies cannot introduce call or invoke administrative syntax. -/
theorem browser_step_free (b : HostBindings) (action : BrowserAction)
 (c d : BrowserConfig) (step : BrowserStep b action c d)
 (currentInst : c.frame.inst=RepairedInitialization.inst)
 (frames : CallFrameInstances.codeFrames RepairedInitialization.inst c.code)
 (tables : c.store.tables=RepairedInitialization.allocated.tables) (safe : codeFree c.code) : codeFree d.code := by
 cases step with
 | internal native => exact reduce_free _ _ _ _ _ _ native currentInst frames tables safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
   IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
  have full : codeFree (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by rw [source];exact safe
  exact llfill_replace hole _ _ full (value_free reply.values)

/-- Every actual prefix preserves direct-call16/invoke16 absence in its
initial scope under the already proved frame/table prefix invariants. -/
theorem browser_run_free (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final)
 (invariants : ∀ acts current, BrowserRun b acts initial current →
  current.frame.inst=RepairedInitialization.inst ∧ CallFrameInstances.codeFrames RepairedInitialization.inst current.code ∧
  current.store.tables=RepairedInitialization.allocated.tables) : codeFree initial.code → codeFree final.code := by
 induction run with
 | refl c => intro safe;exact safe
 | @tail acts action c d e path step ih =>
  intro safe
  have current := invariants acts d path
  exact browser_step_free b action d e step current.1 current.2.1 current.2.2 (ih invariants safe)

/-- With any initial native index except16, the enclosing initialized-call
scope never acquires a direct call16 or invoke16. Wrapper export restrictions
must be derived separately; no numeric count or callee-success premise is added. -/
theorem initialized_run_free (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (callerInst : caller.inst=RepairedInitialization.inst) (other : index≠16)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 codeFree current.code := by
 apply browser_run_free b actions _ current run
 · intro acts before pathBefore
   have frames := CallFrameInstances.initialized_run_frames options b caller world index args callerInst acts before pathBefore
   have tables := StoreTableFrames.prefix_tables options b caller _ world acts before pathBefore
   exact ⟨frames.1,frames.2,tables⟩
 · simpa [code_append,codeFree,instructionFree,NativeCallerGraph.instructionCalls,other] using value_free args

end SectorLisp.WasmBridge.CollectCallScopes
#print axioms SectorLisp.WasmBridge.CollectCallScopes.code_append
#print axioms SectorLisp.WasmBridge.CollectCallScopes.simple_free
#print axioms SectorLisp.WasmBridge.CollectCallScopes.reduce_free
#print axioms SectorLisp.WasmBridge.CollectCallScopes.browser_step_free
#print axioms SectorLisp.WasmBridge.CollectCallScopes.browser_run_free
#print axioms SectorLisp.WasmBridge.CollectCallScopes.initialized_run_free
