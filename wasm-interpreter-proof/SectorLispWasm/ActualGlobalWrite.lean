import SectorLispWasm.CollectorLocalWrite
namespace SectorLisp.WasmBridge.ActualGlobalWrite
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude
private theorem focused_single {index depth : Nat} {hole : Lholed}
 {value : Wasm.Value} {values tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
 (constant : constList values=true) (nonconstant : isConst opcode=false)
 (filled : LfilledInd depth hole (values++[opcode])
  (.basic (.const value)::.basic (.setGlobal index)::tail)) :
 depth=0 ∧ ∃ pre post, constList pre=true ∧ hole=.base pre post ∧
  [.basic (.const value)]=pre++values ∧ opcode=.basic (.setGlobal index) := by
 generalize sourceEq : .basic (.const value)::.basic (.setGlobal index)::tail=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have allConst : constList (pre++values)=true := by
   simpa only [constList,List.all_append,Bool.and_eq_true] using And.intro preConst constant
  have found := first_values [.basic (.const value)] (.basic (.setGlobal index)) tail (pre++values) opcode post
   rfl nonconstant rfl allConst (by simpa [List.append_assoc] using sourceEq)
  exact ⟨rfl,pre,post,preConst,rfl,found.1,found.2.1.symm⟩
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have found := first_values [.basic (.const value)] (.basic (.setGlobal index)) tail pre
   (.label arity continuation inner) post rfl rfl rfl preConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1

private theorem no_prefixed_trap {index depth : Nat} {hole : Lholed}
 {front pre post tail : List AdministrativeInstruction}
 (prefixConst : constList front=true) (constant : constList pre=true)
 (filled : LfilledInd depth hole (pre++[.trap]++post) (front++ .basic (.setGlobal index)::tail)) : False := by
 generalize sourceEq : front++ .basic (.setGlobal index)::tail=whole at filled
 cases filled with
 | lfilledBase before code after beforeConst =>
  have allConst : constList (before++pre)=true := by
   simpa only [constList,List.all_append,Bool.and_eq_true] using And.intro beforeConst constant
  have found := first_values front (.basic (.setGlobal index)) tail (before++pre) .trap (post++after)
   rfl rfl prefixConst allConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1
 | lfilledRec depth before arity continuation hole after code inner beforeConst nested =>
  have found := first_values front (.basic (.setGlobal index)) tail before (.label arity continuation inner) after
   rfl rfl prefixConst beforeConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1

theorem reduce_computed (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (value : Wasm.Value) (tail next : List AdministrativeInstruction)
 (actual : Reduce store frame (.basic (.const value)::.basic (.setGlobal index)::tail) out after next) :
 supdateGlob store frame.inst index value=some out := by
 rcases reduce_focus actual with
  ⟨depth,hole,values,opcode,result,constant,nonconstant,leaf,filled,refilled⟩ |
  ⟨depth,hole,pre,post,constant,_,filled,_,_⟩
 · obtain ⟨rfl,pre,post,preConst,rfl,frontEq,rfl⟩ :=
    focused_single constant nonconstant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
   cases pre with
   | nil =>
    simp only [List.nil_append] at frontEq
    subst values
    only_one_reduction leaf
    all_goals first
    | assumption
    | exact False.elim (no_prefixed_trap (front:=[.basic (.const value)]) (tail:=[]) (pre:=[]) (post:=[])
       rfl rfl ((lfilled_Ind_Equivalent _ _ _ _).mp (by assumption)))
   | cons head rest =>
    have length := congrArg List.length frontEq
    have empty : values=[] := by
     apply List.eq_nil_of_length_eq_zero
     simp only [List.length_cons,List.length_nil,List.length_append] at length
     omega
    subst values
    only_one_reduction leaf
    all_goals exact False.elim (no_prefixed_trap (front:=[]) (tail:=[]) (pre:=[]) (post:=[])
      rfl rfl ((lfilled_Ind_Equivalent _ _ _ _).mp (by assumption)))
 · exact False.elim (no_prefixed_trap (front:=[.basic (.const value)]) rfl constant
    ((lfilled_Ind_Equivalent _ _ _ _).mp filled))
/-- Every actual global write supplies both successful lookups and its exact
updated value/store/frame/tail. Initial presence is not assumed. -/
theorem reduce_write (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (value : Wasm.Value) (tail next : List AdministrativeInstruction)
 (actual : Reduce store frame (.basic (.const value)::.basic (.setGlobal index)::tail) out after next) :
 ∃ address old, frame.inst.globs[index]?=some address ∧ store.globals[address]?=some old ∧
 out=writeGlobal store address old value ∧ after=frame ∧ next=tail ∧
 out.globals[address]?=some {old with val:=value} := by
 have computed := reduce_computed index store out frame after value tail next actual
 have known : Reduce store frame (.basic (.const value)::.basic (.setGlobal index)::tail)
  out frame tail := by
  simpa using SectorLisp.WasmBridge.reduce_append (Reduce.setGlobal computed) tail
 have shape : after=frame ∧ next=tail := by
  rcases reduce_det known actual with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    exact ⟨equal.2.1.symm,equal.2.2.symm⟩
  · obtain ⟨_,_,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome] at impossible
  · obtain ⟨_,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome] at impossible
 cases binding : frame.inst.globs[index]? with
 | none => simp [supdateGlob,sglobInd,optionBind,binding] at computed
 | some address =>
  cases found : store.globals[address]? with
  | none => simp [supdateGlob,sglobInd,optionBind,binding,supdateGlobS,found] at computed
  | some old =>
   have exactUpdate := global_write_success store frame.inst index address old value binding found
   rw [exactUpdate] at computed
   simp only [Option.some.injEq] at computed
   subst out
   exact ⟨address,old,rfl,found,rfl,shape.1,shape.2,
    global_write_lookup store address old value found⟩

/-- The SAME actual labeled caller write has this exact global update. -/
theorem labeled_write (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (value : Wasm.Value) (tail next : List AdministrativeInstruction)
 (actual : Reduce store frame [.label 1 [] (.basic (.const value)::.basic (.setGlobal index)::tail)] out after next) :
 ∃ address old, frame.inst.globs[index]?=some address ∧ store.globals[address]?=some old ∧
 out=writeGlobal store address old value ∧ after=frame ∧ next=[.label 1 [] tail] ∧
 out.globals[address]?=some {old with val:=value} := by
 obtain ⟨inner,shape,inside⟩ := reduce_det_label_nil
  (by simp [toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine]) actual
 obtain ⟨address,old,binding,found,update,sameFrame,sameCode,lookup⟩ :=
  reduce_write index store out frame after value tail inner inside
 exact ⟨address,old,binding,found,update,sameFrame,by simpa [sameCode] using shape,lookup⟩

/-- An actual browser write is internal and supplies the original mapping,
old global and exact updated lookup, preserving the caller frame/world. -/
theorem browser_write (index : Nat) (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (value : Wasm.Value) (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action
  ⟨store,frame,[.label 1 [] (.basic (.const value)::.basic (.setGlobal index)::tail)],world⟩ current) :
 action=.internal ∧ ∃ address old, frame.inst.globs[index]?=some address ∧ store.globals[address]?=some old ∧
 current=⟨writeGlobal store address old value,frame,[.label 1 [] tail],world⟩ ∧
 current.store.globals[address]?=some {old with val:=value} := by
 cases actual with
 | internal actual =>
  obtain ⟨address,old,binding,found,rfl,rfl,rfl,lookup⟩ := labeled_write index _ _ _ _ value tail _ actual
  exact ⟨rfl,address,old,binding,found,rfl,lookup⟩
 | host pending response =>
  have absent : toVal [.label 1 [] (.basic (.const value)::.basic (.setGlobal index)::tail)]=none := by
   simp [toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine]
  rw [absent] at pending
  contradiction

end SectorLisp.WasmBridge.ActualGlobalWrite
#print axioms SectorLisp.WasmBridge.ActualGlobalWrite.reduce_computed
#print axioms SectorLisp.WasmBridge.ActualGlobalWrite.reduce_write
#print axioms SectorLisp.WasmBridge.ActualGlobalWrite.labeled_write
#print axioms SectorLisp.WasmBridge.ActualGlobalWrite.browser_write
