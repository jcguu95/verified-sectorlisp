import SectorLispWasm.ApplicationMarkSave
import IrisWasm.Helpers.IrisWasmDeterm

namespace SectorLisp.WasmBridge.ApplicationPreambleRead
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude

private theorem const_prefix_nil {pre rest tail : List AdministrativeInstruction}
    (constant : constList pre=true)
    (source : pre++rest=.basic (.getGlobal 1)::tail) : pre=[] := by
  cases pre with
  | nil => rfl
  | cons head rest =>
    have headConst : isConst head=true := by
      have parts : isConst head=true ∧ constList rest=true := by simpa [constList] using constant
      exact parts.1
    have headEq : head=.basic (.getGlobal 1) := by
      simpa using congrArg List.head? source
    simp [headEq,isConst] at headConst

/-- A real reduction focus cannot skip the nonconstant getGlobal at the head.
The remaining code is arbitrary, including a passive collector call. -/
private theorem focused_read {depth : Nat} {hole : Lholed}
    {values tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
    (constant : constList values=true)
    (filled : LfilledInd depth hole (values++[opcode]) (.basic (.getGlobal 1)::tail)) :
    values=[] ∧ opcode=.basic (.getGlobal 1) := by
  generalize sourceEq : .basic (.getGlobal 1)::tail=whole at filled
  cases filled with
  | lfilledBase pre code post preConst =>
    have preNil := const_prefix_nil preConst (by simpa [List.append_assoc] using sourceEq.symm)
    subst pre
    have valuesNil := const_prefix_nil constant (by simpa [List.append_assoc] using sourceEq.symm)
    subst values
    exact ⟨rfl,by simpa using (congrArg List.head? sourceEq).symm⟩
  | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
    have preNil := const_prefix_nil preConst (by simpa [List.append_assoc] using sourceEq.symm)
    subst pre
    have impossible := congrArg List.head? sourceEq
    simp at impossible

private theorem no_head_trap {depth : Nat} {hole : Lholed}
    {pre post tail : List AdministrativeInstruction}
    (constant : constList pre=true)
    (filled : LfilledInd depth hole (pre++[.trap]++post) (.basic (.getGlobal 1)::tail)) : False := by
  generalize sourceEq : .basic (.getGlobal 1)::tail=whole at filled
  cases filled with
  | lfilledBase before code after beforeConst =>
    have beforeNil := const_prefix_nil beforeConst (by simpa [List.append_assoc] using sourceEq.symm)
    subst before
    have preNil := const_prefix_nil constant (by simpa [List.append_assoc] using sourceEq.symm)
    subst pre
    have impossible := congrArg List.head? sourceEq
    simp at impossible
  | lfilledRec depth before arity continuation hole after code inner beforeConst nested =>
    have beforeNil := const_prefix_nil beforeConst (by simpa [List.append_assoc] using sourceEq.symm)
    subst before
    have impossible := congrArg List.head? sourceEq
    simp at impossible

/-- Every actual preamble read supplies a successful logical-global lookup.
No future collector success or initial global-presence premise is used. -/
theorem reduce_lookup (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame (.basic (.getGlobal 1)::tail) out after next) :
    ∃ value, sglobVal store frame.inst 1=some value := by
  rcases reduce_focus step with
    ⟨depth,hole,values,opcode,result,constant,_,leaf,filled,_⟩ |
    ⟨depth,hole,pre,post,constant,_,filled,_,_⟩
  · obtain ⟨rfl,rfl⟩ := focused_read constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
    simp only [List.nil_append] at leaf
    only_one_reduction leaf
    all_goals exact ⟨_,by assumption⟩
  · exact False.elim (no_head_trap constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled))

/-- Missing logical global1 has no actual successor at this preamble phase,
even though the passive application tail contains call16. -/
theorem missing_lookup_no_reduce (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction) (missing : sglobVal store frame.inst 1=none) :
    ¬ Reduce store frame (.basic (.getGlobal 1)::tail) out after next := by
  intro step
  obtain ⟨value,found⟩ := reduce_lookup store out frame after tail next step
  rw [missing] at found
  contradiction

/-- All actual successors of this read are exact; the foundation's grow/trap
alternatives are excluded only at this nongrow, nontrap instruction. -/
theorem reduce_read (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame (.basic (.getGlobal 1)::tail) out after next) :
    ∃ value, sglobVal store frame.inst 1=some value ∧ out=store ∧ after=frame ∧
      next=.basic (.const value)::tail := by
  obtain ⟨value,found⟩ := reduce_lookup store out frame after tail next step
  have known : Reduce store frame (.basic (.getGlobal 1)::tail) store frame
      (.basic (.const value)::tail) := by
    simpa using SectorLisp.WasmBridge.reduce_append (Reduce.getGlobal found) tail
  rcases IrisWasm.reduce_det known step with equal | grow | trap
  · simp only [Prod.mk.injEq] at equal
    exact ⟨value,found,equal.1.symm,equal.2.1.symm,equal.2.2.symm⟩
  · obtain ⟨index,depth,impossible⟩ := grow
    simp [firstInstr,firstInstrInstr,findFirstSome] at impossible
  · obtain ⟨depth,_,_,impossible,_⟩ := trap
    simp [firstInstr,firstInstrInstr,findFirstSome] at impossible

/-- A real read under the actual application label supplies the same lookup;
the label is stripped by the foundation's reduction inversion, not by choosing
a constructed successful execution. -/
theorem labeled_lookup (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame [.label 1 [] (.basic (.getGlobal 1)::tail)] out after next) :
    ∃ value, sglobVal store frame.inst 1=some value := by
  obtain ⟨inner,_,actual⟩ := reduce_det_label_nil (by simp [toVal,toValInstr,mergeValuesList]) step
  exact reduce_lookup store out frame after tail inner actual

/-- Every specified actual labeled read has its original store/frame and exact
constant/setLocal continuation, including cases with arbitrary initial globals. -/
theorem labeled_read (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame [.label 1 [] (.basic (.getGlobal 1)::tail)] out after next) :
    ∃ value, sglobVal store frame.inst 1=some value ∧ out=store ∧ after=frame ∧
      next=[.label 1 [] (.basic (.const value)::tail)] := by
  obtain ⟨inner,shape,actual⟩ := reduce_det_label_nil (by simp [toVal,toValInstr,mergeValuesList]) step
  obtain ⟨value,found,sameStore,sameFrame,sameCode⟩ := reduce_read store out frame after tail inner actual
  exact ⟨value,found,sameStore,sameFrame,by simpa [sameCode] using shape⟩

/-- The actual initialized instance resolves this observed logical read to
physical slot1. Its Global and value are obtained from the actual step. -/
theorem application_lookup (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (instanceEq : frame.inst=RepairedInitialization.inst)
    (step : Reduce store frame [.label 1 [] (.basic (.getGlobal 1)::tail)] out after next) :
    ∃ global, store.globals[1]?=some global := by
  obtain ⟨value,found⟩ := labeled_lookup store out frame after tail next step
  rw [instanceEq] at found
  change (store.globals[1]?).map Global.val=some value at found
  cases actual : store.globals[1]? with
  | none => simp [actual] at found
  | some global => exact ⟨global,rfl⟩

/-- Every real normal browser step at the labeled read is the exact Core read;
there is no competing typed-host resumption at this phase. -/
theorem browser_labeled_read (b : HostBindings) (store : StoreRecord)
    (frame : Frame) (world : HostWorld) (tail : List AdministrativeInstruction)
    (action : BrowserAction) (current : BrowserConfig)
    (step : BrowserStep b action
      ⟨store,frame,[.label 1 [] (.basic (.getGlobal 1)::tail)],world⟩ current) :
    ∃ value, sglobVal store frame.inst 1=some value ∧ action=.internal ∧
      current=⟨store,frame,[.label 1 [] (.basic (.const value)::tail)],world⟩ := by
  cases step with
  | internal actual =>
    obtain ⟨value,found,rfl,rfl,rfl⟩ := labeled_read _ _ _ _ _ _ actual
    exact ⟨value,found,rfl,rfl⟩
  | host pending response =>
    have absent : toVal [.label 1 [] (.basic (.getGlobal 1)::tail)]=none := by
      simp [toVal,toValInstr,mergeValuesList]
    rw [absent] at pending
    contradiction

end SectorLisp.WasmBridge.ApplicationPreambleRead
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.reduce_lookup
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.missing_lookup_no_reduce
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.reduce_read
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.labeled_lookup
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.labeled_read
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.application_lookup
#print axioms SectorLisp.WasmBridge.ApplicationPreambleRead.browser_labeled_read
