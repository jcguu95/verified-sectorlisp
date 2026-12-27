import SectorLispWasm.NativeFrameOrigins

namespace SectorLisp.WasmBridge.ActiveStackShape
open Wasm
/-- Original basic syntax may wait after the active instruction; administrative
local/label/invoke/host scopes may not be suspended in that suffix. -/
def plain : List AdministrativeInstruction → Prop
 | [] => True
 | .basic _ :: rest => plain rest
 | _ :: _ => False
mutual
 def instructionShape : AdministrativeInstruction → Prop
  | .label _ continuation body => plain continuation ∧ codeShape body
  | .local _ _ body => codeShape body
  | _ => True
 def codeShape : List AdministrativeInstruction → Prop
  | [] => True
  | first::rest => instructionShape first ∧ if isConst first then codeShape rest else plain rest
end
@[simp] theorem plain_append (left right : List AdministrativeInstruction) :
 plain (left++right) ↔ plain left ∧ plain right := by
 induction left with
 | nil => simp [plain]
 | cons first rest ih => cases first <;> simp_all [plain]

private theorem plain_shape (code : List AdministrativeInstruction) (safe : plain code) : codeShape code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  cases first <;> simp_all [plain,codeShape,instructionShape]

private theorem basic_plain (body : Wasm.Expr) : plain (toEList body) := by
 induction body with
 | nil => trivial
 | cons first rest ih => exact ih
private theorem basic_shape (body : Wasm.Expr) : codeShape (toEList body) := plain_shape _ (basic_plain body)

private theorem const_plain (code : List AdministrativeInstruction) (constant : constList code=true) : plain code := by
 induction code with
 | nil => trivial
 | cons first rest ih =>
  have split : isConst first=true ∧ constList rest=true := by simpa [constList,List.all_cons] using constant
  cases first <;> simp_all [isConst,plain]
private theorem const_shape (code : List AdministrativeInstruction) (constant : constList code=true) : codeShape code :=
 plain_shape code (const_plain code constant)

/-- An appended suffix must be basic-only once the prefix has a non-value. -/
@[simp] theorem code_append (left right : List AdministrativeInstruction) :
 codeShape (left++right) ↔ codeShape left ∧ if constList left then codeShape right else plain right := by
 induction left with
 | nil => simp [codeShape,constList]
 | cons first rest ih =>
  cases constant : isConst first <;> simp_all [codeShape,plain_append,constList,List.all_cons,and_assoc]

private theorem const_prefix (pre code : List AdministrativeInstruction) (constant : constList pre=true) :
 codeShape (pre++code) ↔ codeShape code := by
 have safe := const_shape pre constant
 simp [code_append,constant,safe]

private theorem filled_projection {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : codeShape whole) : codeShape code := by
 induction filled with
 | lfilledBase pre code post constant =>
  have part : codeShape (code++post) := by
   simpa only [List.append_assoc,const_prefix pre (code++post) constant] using safe
  exact ((code_append code post).mp part).1
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have part : codeShape (.label arity continuation inner::post) := by
   have prefixed : codeShape (pre++([.label arity continuation inner]++post)) := by simpa only [List.append_assoc] using safe
   simpa only [List.singleton_append] using (const_prefix pre _ constant).mp prefixed
  have innerSafe : codeShape inner := part.1.2
  exact ih innerSafe

private theorem filled_replace {depth : Nat} {hole : Lholed} {code whole : List AdministrativeInstruction}
 (filled : LfilledInd depth hole code whole) (safe : codeShape whole) (nonconstant : constList code=false)
 {next final : List AdministrativeInstruction} (refilled : LfilledInd depth hole next final)
 (nextSafe : codeShape next) : codeShape final := by
 induction filled generalizing next final with
 | lfilledBase pre code post constant =>
  have part : codeShape (code++post) := by
   simpa only [List.append_assoc,const_prefix pre (code++post) constant] using safe
  have postSafe : plain post := by simpa [nonconstant] using ((code_append code post).mp part).2
  cases refilled
  rw [List.append_assoc]
  apply (const_prefix _ _ constant).mpr
  apply (code_append _ _).mpr
  exact ⟨nextSafe,by split;exact plain_shape _ postSafe;exact postSafe⟩
 | lfilledRec depth pre arity continuation hole post code inner constant filled ih =>
  have part : codeShape (.label arity continuation inner::post) := by
   have prefixed : codeShape (pre++([.label arity continuation inner]++post)) := by simpa only [List.append_assoc] using safe
   simpa only [List.singleton_append] using (const_prefix pre _ constant).mp prefixed
  have parts : plain continuation ∧ codeShape inner ∧ plain post := by
   simpa [codeShape,instructionShape,isConst,and_assoc] using part
  cases refilled with
  | lfilledRec depth pre arity continuation hole post next innerNext constant refilled =>
   have innerSafe := ih parts.2.1 nonconstant refilled nextSafe
   rw [List.append_assoc]
   apply (const_prefix _ _ constant).mpr
   simpa [List.singleton_append,codeShape,instructionShape,isConst,and_assoc] using And.intro parts.1 (And.intro innerSafe parts.2.2)

/-- A real Core step cannot reduce a value-only source hole. -/
theorem reduce_nonconstant (s out : StoreRecord) (frame after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s frame code out after next) : constList code=false := by
 cases constant : constList code with
 | false => rfl
 | true => exact False.elim (IrisWasm.values_no_reduce step constant)

/-- All pure reductions retain a single active administrative chain; surviving
label continuations and every inactive suffix remain original basic syntax. -/
theorem simple_shape (code next : List AdministrativeInstruction) (step : ReduceSimple code next)
 (safe : codeShape code) : codeShape next := by
 cases step <;> simp_all [codeShape,instructionShape,plain,code_append,isConst]
 all_goals try apply const_shape <;> assumption
 case br => exact ⟨const_shape _ (by assumption),plain_shape _ safe.1⟩

/-- Every actual Core step retains the active-stack shape, including native
invocation, label/local contexts, returns/traps and both memory.grow branches. -/
theorem reduce_shape (s out : StoreRecord) (frame after : Frame)
 (code next : List AdministrativeInstruction) (step : Reduce s frame code out after next) :
 codeShape code → codeShape next := by
 induction step <;> intro safe
 case simple step => exact simple_shape _ _ step safe
 all_goals try simp_all [codeShape,instructionShape,plain,code_append,isConst,basic_shape]
 all_goals try apply const_shape <;> assumption
 case label store frame inner whole nextStore nextFrame next final depth hole step filled refilled ih =>
  have source := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  have result := (lfilled_Ind_Equivalent _ _ _ _).mp refilled
  exact filled_replace source safe (reduce_nonconstant _ _ _ _ _ _ step) result (ih (filled_projection source safe))

private theorem value_plain (values : List Wasm.Value) : plain (vToEList values) := by
 induction values with
 | nil => trivial
 | cons first rest ih => exact ih
private theorem value_shape (values : List Wasm.Value) : codeShape (vToEList values) := plain_shape _ (value_plain values)
private theorem value_prefix (values : List Wasm.Value) (code : List AdministrativeInstruction) :
 codeShape (vToEList values++code) ↔ codeShape code := const_prefix _ _ (v_to_e_is_const_list values)

private theorem llfill_replace (hole : IrisWasm.Llholed) (code next : List AdministrativeInstruction)
 (safe : codeShape (IrisWasm.llfill hole code)) (nonconstant : constList code=false)
 (nextSafe : codeShape next) : codeShape (IrisWasm.llfill hole next) := by
 induction hole with
 | base pre post =>
  have part : codeShape (code++post) := by
   simpa only [IrisWasm.llfill,List.append_assoc,value_prefix] using safe
  have postSafe : plain post := by simpa [nonconstant] using ((code_append code post).mp part).2
  simp only [IrisWasm.llfill,List.append_assoc,value_prefix]
  apply (code_append _ _).mpr
  exact ⟨nextSafe,by split;exact plain_shape _ postSafe;exact postSafe⟩
 | label pre arity continuation hole post ih =>
  have part : codeShape (.label arity continuation (IrisWasm.llfill hole code)::post) := by
   simpa only [IrisWasm.llfill,value_prefix] using safe
  have parts : plain continuation ∧ codeShape (IrisWasm.llfill hole code) ∧ plain post := by
   simpa [codeShape,instructionShape,isConst,and_assoc] using part
  simp only [IrisWasm.llfill,value_prefix]
  simpa [codeShape,instructionShape,isConst,and_assoc] using And.intro parts.1 (And.intro (ih parts.2.1) parts.2.2)
 | «local» pre arity frame hole post ih =>
  have part : codeShape (.local arity frame (IrisWasm.llfill hole code)::post) := by
   simpa only [IrisWasm.llfill,value_prefix] using safe
  have parts : codeShape (IrisWasm.llfill hole code) ∧ plain post := by
   simpa [codeShape,instructionShape,isConst] using part
  simp only [IrisWasm.llfill,value_prefix]
  simpa [codeShape,instructionShape,isConst] using And.intro (ih parts.1) parts.2

/-- Every actual typed host response retains the single active stack. The saved
host hole is recovered exactly; result values cannot introduce another scope. -/
theorem browser_step_shape (b : HostBindings) (action : BrowserAction)
 (c d : BrowserConfig) (step : BrowserStep b action c d) (safe : codeShape c.code) : codeShape d.code := by
 cases step with
 | internal native => exact reduce_shape _ _ _ _ _ _ native safe
 | @host store frame code world tf index args hole reply pending response =>
  have source : IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]=code :=
   IrisWasm.of_to_val code (.callHostV tf (.hostfuncidx index) args hole) pending
  have full : codeShape (IrisWasm.llfill hole [.callHost tf (.hostfuncidx index) args]) := by
   rw [source];exact safe
  exact llfill_replace hole _ _ full rfl (value_shape reply.values)

/-- All finite real Core/host prefixes retain the active-stack shape, regardless
of count/capacity, closure table or successful-callee assumptions. -/
theorem browser_run_shape (b : HostBindings) (actions : List BrowserAction)
 (initial final : BrowserConfig) (run : BrowserRun b actions initial final) :
 codeShape initial.code → codeShape final.code := by
 induction run with
 | refl c => intro safe;exact safe
 | @tail acts action c d e path step ih => intro safe;exact browser_step_shape b action d e step (ih safe)

/-- Every actual initialized call prefix has only one active administrative
chain: all label continuations and suffixes behind a non-value focus are basic
syntax. No inactive local frames are hidden there. Numeric histories remain open. -/
theorem initialized_run_shape (options : RepairedReader.BrowserWarmup.Options)
 (b : HostBindings) (caller : Frame) (world : HostWorld) (index : Nat) (args : List Wasm.Value)
 (actions : List BrowserAction) (current : BrowserConfig)
 (run : BrowserRun b actions
  ⟨RepairedReader.BrowserWarmup.restored options,caller,vToEList args++[.basic (.call index)],world⟩ current) :
 codeShape current.code := by
 apply browser_run_shape b actions _ current run
 apply (value_prefix args _).mpr
 simp [codeShape,instructionShape,isConst,plain]

/-- At every value-prefix focus, its inactive suffix is original basic syntax.
This extracts the exact no-suspended-scope property for actual contexts. -/
theorem focus_shape (pre post : List AdministrativeInstruction) (focus : AdministrativeInstruction)
 (constant : constList pre=true) (active : isConst focus=false)
 (safe : codeShape (pre++focus::post)) : instructionShape focus ∧ plain post := by
 have inner := (const_prefix pre _ constant).mp safe
 simpa [codeShape,active] using inner

/-- Every instruction in a passive suffix is basic: local/label/invoke/host
administrative scopes cannot be suspended there. -/
theorem plain_basic (code : List AdministrativeInstruction) (safe : plain code)
 (instruction : AdministrativeInstruction) (member : instruction∈code) :
 ∃ basic, instruction=.basic basic := by
 induction code with
 | nil => simp at member
 | cons first rest ih =>
  cases first <;> simp_all [plain]
  rename_i basic
  rcases member with equal | inside
  · exact ⟨basic,equal⟩
  · exact ih inside

end SectorLisp.WasmBridge.ActiveStackShape

#print axioms SectorLisp.WasmBridge.ActiveStackShape.plain_append
#print axioms SectorLisp.WasmBridge.ActiveStackShape.code_append
#print axioms SectorLisp.WasmBridge.ActiveStackShape.reduce_nonconstant
#print axioms SectorLisp.WasmBridge.ActiveStackShape.simple_shape
#print axioms SectorLisp.WasmBridge.ActiveStackShape.reduce_shape
#print axioms SectorLisp.WasmBridge.ActiveStackShape.browser_step_shape
#print axioms SectorLisp.WasmBridge.ActiveStackShape.browser_run_shape
#print axioms SectorLisp.WasmBridge.ActiveStackShape.initialized_run_shape
#print axioms SectorLisp.WasmBridge.ActiveStackShape.focus_shape
#print axioms SectorLisp.WasmBridge.ActiveStackShape.plain_basic
