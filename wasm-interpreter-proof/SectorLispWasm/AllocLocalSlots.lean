import SectorLispWasm.NativeLocalSlots
import SectorLispWasm.AllocBody
import SectorLispWasm.CollectorLocalWrite
namespace SectorLisp.WasmBridge.AllocLocalSlots
open Wasm
open NativeLocalSlots (instructionWrites expressionWrites)
mutual
 def instructionFree : AdministrativeInstruction → Prop
  | .basic instruction => instructionWrites 2 instruction=false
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
 codeFree (toEList body) ↔ expressionWrites 2 body=false := by
 induction body with
 | nil => simp [codeFree,toEList,expressionWrites]
 | cons first rest ih =>
  change (instructionWrites 2 first=false ∧ codeFree (toEList rest)) ↔ _
  simp [expressionWrites,ih]

private theorem const_instruction (instruction : AdministrativeInstruction)
 (constant : isConst instruction=true) : instructionFree instruction := by
 cases instruction <;> simp_all [instructionFree,isConst]
 case basic instruction => cases instruction <;> simp_all [instructionWrites]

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


/-- Pure reductions do not introduce a local2 write in the current native scope.
Child local frames are separate scopes; both label branches remain tracked. -/
theorem simple_free (code next : List AdministrativeInstruction)
 (step : ReduceSimple code next) (safe : codeFree code) : codeFree next := by
 cases step <;> simp_all [codeFree,instructionFree,code_append,instructionWrites]
 all_goals try apply const_free <;> assumption

/-- Every actual Core reduction preserves absence of direct local2 writes in
its current scope, including both memory growth branches and nested contexts. -/
theorem reduce_free (s out : StoreRecord) (f after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s f code out after next) :
 codeFree code → codeFree next := by
 induction step <;> intro safe
 case simple step => exact simple_free _ _ step safe
 all_goals try simp_all [codeFree,instructionFree,code_append,instructionWrites,basic_free]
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

/-- Real host resumption cannot introduce a direct local2 write in its caller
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

/-- Absence of direct local2 writes in the initial scope survives every real
finite Core/host prefix, regardless of closure table or count/capacity bounds. -/
theorem browser_run_free (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 codeFree initial.code → codeFree final.code := by
 induction run with
 | refl c => intro safe;exact safe
 | @tail acts action c d e path step ih => intro safe;exact browser_step_free b action d e step (ih safe)

/-- Without a direct local2 write, the actual caller frame's slot is unchanged.
Child native locals are separate; both memory.grow branches preserve the slot. -/
theorem reduce_slot (s out : StoreRecord) (frame after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s frame code out after next) :
 codeFree code → after.locs[2]?=frame.locs[2]? := by
 induction step <;> intro safe
 all_goals try rfl
 all_goals try simp_all [codeFree,instructionFree,instructionWrites]
 case label step filled refilled ih =>
  exact ih (filled_projection ((lfilled_Ind_Equivalent _ _ _ _).mp filled) safe)

/-- Typed host resumption preserves the actual current caller slot. -/
theorem browser_step_slot (b : HostBindings) (action : BrowserAction)
 (current final : BrowserConfig) (step : BrowserStep b action current final)
 (safe : codeFree current.code) : final.frame.locs[2]?=current.frame.locs[2]? := by
 cases step with
 | internal native => exact reduce_slot _ _ _ _ _ _ native safe
 | host pending response => rfl

/-- Every specified real finite scope run preserves local2 from a write-free start. -/
theorem browser_run_slot (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 codeFree initial.code → final.frame.locs[2]?=initial.frame.locs[2]? := by
 induction run with
 | refl c => intro safe; rfl
 | @tail acts action c d e path step ih =>
  intro safe
  exact (browser_step_slot b action d e step (browser_run_free b acts c d path safe)).trans (ih safe)

/-- The decoded alloc tail following its actual count save never writes the
caller's local2. Child locals are separate scopes, including all host prefixes. -/
theorem alloc_tail_free : codeFree [.label 1 [] (toEList (AllocBody.body.drop 3))] := by
 simp [codeFree,instructionFree,instructionWrites,AllocBody.body,toEList]

/-- Every actual post-save prefix of alloc retains that same index. -/
theorem alloc_tail_slot (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (saved : Wasm.Value) (lookup : frame.locs[2]?=some saved)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions ⟨store,frame,[.label 1 [] (toEList (AllocBody.body.drop 3))],world⟩ current) :
 current.frame.locs[2]?=some saved := by
 have same := browser_run_slot b actions _ current run alloc_tail_free
 exact same.trans lookup

/-- The real count save supplies its slot bound and exact saved value; all
later supplied actual prefixes retain it. No initial-slot premise is added. -/
theorem saved_tail_slot (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (saved : Wasm.Value) (action : BrowserAction) (after current : BrowserConfig)
 (actual : BrowserStep b action
  ⟨store,frame,[.label 1 [] (.basic (.const saved)::.basic (.setLocal 2)::toEList (AllocBody.body.drop 3))],world⟩ after)
 (actions : List BrowserAction) (run : BrowserRun b actions after current) :
 2<frame.locs.length ∧ action=.internal ∧ current.frame.locs[2]?=some saved := by
 have stored := CollectorLocalWrite.browser_slot 2 b store frame world saved
  (toEList (AllocBody.body.drop 3)) action after actual
 obtain ⟨bound,rfl,rfl⟩ := CollectorLocalWrite.browser_write 2 b store frame world saved
  (toEList (AllocBody.body.drop 3)) action after actual
 exact ⟨bound,rfl,alloc_tail_slot b store (setLocalFrame frame 2 saved) world saved stored actions current run⟩

end SectorLisp.WasmBridge.AllocLocalSlots
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.code_append
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.simple_free
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.reduce_free
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.browser_step_free
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.browser_run_free
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.reduce_slot
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.browser_step_slot
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.browser_run_slot
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.alloc_tail_free
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.alloc_tail_slot
#print axioms SectorLisp.WasmBridge.AllocLocalSlots.saved_tail_slot

