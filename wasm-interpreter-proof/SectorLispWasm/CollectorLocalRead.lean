import SectorLispWasm.ApplicationMarkSave
import IrisWasm.Helpers.IrisWasmDeterm

namespace SectorLisp.WasmBridge.CollectorLocalRead
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude

private theorem const_prefix_nil {index : Nat} {pre rest tail : List AdministrativeInstruction}
    (constant : constList pre=true)
    (source : pre++rest=.basic (.getLocal index)::tail) : pre=[] := by
  cases pre with
  | nil => rfl
  | cons head rest =>
    have headConst : isConst head=true := by
      have parts : isConst head=true ∧ constList rest=true := by simpa [constList] using constant
      exact parts.1
    have headEq : head=.basic (.getLocal index) := by
      simpa using congrArg List.head? source
    simp [headEq,isConst] at headConst

/-- A real reduction focus cannot skip the nonconstant getLocal at the head.
The remaining code is arbitrary, including a passive collector call. -/
private theorem focused_read {index : Nat} {depth : Nat} {hole : Lholed}
    {values tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
    (constant : constList values=true)
    (filled : LfilledInd depth hole (values++[opcode]) (.basic (.getLocal index)::tail)) :
    values=[] ∧ opcode=.basic (.getLocal index) := by
  generalize sourceEq : .basic (.getLocal index)::tail=whole at filled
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

private theorem no_head_trap {index : Nat} {depth : Nat} {hole : Lholed}
    {pre post tail : List AdministrativeInstruction}
    (constant : constList pre=true)
    (filled : LfilledInd depth hole (pre++[.trap]++post) (.basic (.getLocal index)::tail)) : False := by
  generalize sourceEq : .basic (.getLocal index)::tail=whole at filled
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

/-- Every actual preamble read supplies a successful local lookup.
No future collector success or initial global-presence premise is used. -/
theorem reduce_lookup (index : Nat) (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame (.basic (.getLocal index)::tail) out after next) :
    ∃ value, frame.locs[index]?=some value := by
  rcases reduce_focus step with
    ⟨depth,hole,values,opcode,result,constant,_,leaf,filled,_⟩ |
    ⟨depth,hole,pre,post,constant,_,filled,_,_⟩
  · obtain ⟨rfl,rfl⟩ := focused_read constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
    simp only [List.nil_append] at leaf
    only_one_reduction leaf
    all_goals exact ⟨_,by assumption⟩
  · exact False.elim (no_head_trap constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled))

/-- A missing local slot has no actual successor at this preamble phase,
even though the passive application tail contains call16. -/
theorem missing_lookup_no_reduce (index : Nat) (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction) (missing : frame.locs[index]?=none) :
    ¬ Reduce store frame (.basic (.getLocal index)::tail) out after next := by
  intro step
  obtain ⟨value,found⟩ := reduce_lookup index store out frame after tail next step
  rw [missing] at found
  contradiction

/-- All actual successors of this read are exact; the foundation's grow/trap
alternatives are excluded only at this nongrow, nontrap instruction. -/
theorem reduce_read (index : Nat) (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame (.basic (.getLocal index)::tail) out after next) :
    ∃ value, frame.locs[index]?=some value ∧ out=store ∧ after=frame ∧
      next=.basic (.const value)::tail := by
  obtain ⟨value,found⟩ := reduce_lookup index store out frame after tail next step
  have known : Reduce store frame (.basic (.getLocal index)::tail) store frame
      (.basic (.const value)::tail) := by
    simpa using SectorLisp.WasmBridge.reduce_append (Reduce.getLocal found) tail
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
theorem labeled_lookup (index : Nat) (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame [.label 1 [] (.basic (.getLocal index)::tail)] out after next) :
    ∃ value, frame.locs[index]?=some value := by
  obtain ⟨inner,_,actual⟩ := reduce_det_label_nil (by simp [toVal,toValInstr,mergeValuesList]) step
  exact reduce_lookup index store out frame after tail inner actual

/-- Every specified actual labeled read has its original store/frame and exact
constant continuation, including cases with arbitrary initial locals. -/
theorem labeled_read (index : Nat) (store out : StoreRecord) (frame after : Frame)
    (tail next : List AdministrativeInstruction)
    (step : Reduce store frame [.label 1 [] (.basic (.getLocal index)::tail)] out after next) :
    ∃ value, frame.locs[index]?=some value ∧ out=store ∧ after=frame ∧
      next=[.label 1 [] (.basic (.const value)::tail)] := by
  obtain ⟨inner,shape,actual⟩ := reduce_det_label_nil (by simp [toVal,toValInstr,mergeValuesList]) step
  obtain ⟨value,found,sameStore,sameFrame,sameCode⟩ := reduce_read index store out frame after tail inner actual
  exact ⟨value,found,sameStore,sameFrame,by simpa [sameCode] using shape⟩

/-- Every real normal browser step at the labeled read is the exact Core read;
there is no competing typed-host resumption at this phase. -/
theorem browser_labeled_read (index : Nat) (b : HostBindings) (store : StoreRecord)
    (frame : Frame) (world : HostWorld) (tail : List AdministrativeInstruction)
    (action : BrowserAction) (current : BrowserConfig)
    (step : BrowserStep b action
      ⟨store,frame,[.label 1 [] (.basic (.getLocal index)::tail)],world⟩ current) :
    ∃ value, frame.locs[index]?=some value ∧ action=.internal ∧
      current=⟨store,frame,[.label 1 [] (.basic (.const value)::tail)],world⟩ := by
  cases step with
  | internal actual =>
    obtain ⟨value,found,rfl,rfl,rfl⟩ := labeled_read index _ _ _ _ _ _ actual
    exact ⟨value,found,rfl,rfl⟩
  | host pending response =>
    have absent : toVal [.label 1 [] (.basic (.getLocal index)::tail)]=none := by
      simp [toVal,toValInstr,mergeValuesList]
    rw [absent] at pending
    contradiction


private theorem focused_prefixed {index depth : Nat} {hole : Lholed}
 {front values tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
 (prefixConst : constList front=true) (constant : constList values=true) (nonconstant : isConst opcode=false)
 (filled : LfilledInd depth hole (values++[opcode]) (front++ .basic (.getLocal index)::tail)) :
 opcode=.basic (.getLocal index) := by
 generalize sourceEq : front++ .basic (.getLocal index)::tail=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have allConst : constList (pre++values)=true := by
   simpa only [constList,List.all_append,Bool.and_eq_true] using And.intro preConst constant
  have found := first_values front (.basic (.getLocal index)) tail (pre++values) opcode post
   rfl nonconstant prefixConst allConst (by simpa [List.append_assoc] using sourceEq)
  exact found.2.1.symm
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have found := first_values front (.basic (.getLocal index)) tail pre (.label arity continuation inner) post
   rfl rfl prefixConst preConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1

private theorem no_prefixed_trap {index depth : Nat} {hole : Lholed}
 {front pre post tail : List AdministrativeInstruction}
 (prefixConst : constList front=true) (constant : constList pre=true)
 (filled : LfilledInd depth hole (pre++[.trap]++post) (front++ .basic (.getLocal index)::tail)) : False := by
 generalize sourceEq : front++ .basic (.getLocal index)::tail=whole at filled
 cases filled with
 | lfilledBase before code after beforeConst =>
  have allConst : constList (before++pre)=true := by
   simpa only [constList,List.all_append,Bool.and_eq_true] using And.intro beforeConst constant
  have found := first_values front (.basic (.getLocal index)) tail (before++pre) .trap (post++after)
   rfl rfl prefixConst allConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1
 | lfilledRec depth before arity continuation hole after code inner beforeConst nested =>
  have found := first_values front (.basic (.getLocal index)) tail before (.label arity continuation inner) after
   rfl rfl prefixConst beforeConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1

private theorem local_split_const_frame {X : AdministrativeInstruction}
    {vs1 es2 bef es0 aft es0' : List AdministrativeInstruction}
    {s : StoreRecord} {f : Frame} {s' : StoreRecord} {f' : Frame}
    (hX : isConst X = false) (hc : constList vs1 = true) (hb : constList bef = true)
    (hL : vs1 ++ X :: es2 = bef ++ (es0 ++ aft)) (hsub : Reduce s f es0 s' f' es0') :
    ∃ x y, constList x = true ∧ vs1 = bef ++ x ∧ es0 = x ++ X :: y ∧ es2 = y ++ aft := by
  rcases List.append_eq_append_iff.mp hL with ⟨xs, hbef, h2⟩ | ⟨bs, hvs, h2⟩
  · cases xs with
    | cons a xs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact (not_mem_const (x := X) hb (by simp [hbef]) hX).elim
    | nil =>
      simp only [List.nil_append] at h2
      rcases List.cons_eq_append_iff.mp h2 with ⟨rfl, -⟩ | ⟨ds, rfl, rfl⟩
      · exact (reduce_not_nil hsub rfl).elim
      · exact ⟨[], ds, rfl, by simp [hbef], rfl, rfl⟩
  · subst hvs
    simp only [constList, List.all_append, Bool.and_eq_true] at hc
    rcases List.append_eq_append_iff.mp h2 with ⟨cs, rfl, -⟩ | ⟨ds, rfl, h3⟩
    · simp only [List.all_append, Bool.and_eq_true] at hc
      exact (values_no_reduce hsub hc.2.1).elim
    · rcases List.cons_eq_append_iff.mp h3 with ⟨rfl, -⟩ | ⟨ds', rfl, rfl⟩
      · exact (values_no_reduce hsub (by simpa [constList] using hc.2)).elim
      · exact ⟨bs, ds', hc.2, rfl, rfl, rfl⟩


private theorem local_not_mem (index : Nat) (code : List AdministrativeInstruction)
 (constant : constList code=true) : .basic (.getLocal index)∉code := by
 intro member
 exact not_mem_const constant member rfl
private theorem values_local_not_mem (index : Nat) (values : List Wasm.Value) :
 .basic (.getLocal index)∉vToEList values := by simp [vToEList]

private theorem flat_local_lookup (index : Nat) {store out : StoreRecord} {frame after : Frame}
 {code next : List AdministrativeInstruction} (actual : Reduce store frame code out after next) :
 ∀ front, constList front=true → code=front++[.basic (.getLocal index)] →
 ∃ value, frame.locs[index]?=some value := by
 induction actual
 all_goals intro front constant source
 all_goals have member := source.symm ▸ (List.mem_append_right front (List.mem_cons_self (a:=AdministrativeInstruction.basic (.getLocal index)) (l:=[])))
 all_goals have absent := local_not_mem index front constant
 case simple step =>
  cases step
  case trap hole nonempty filled =>
   have full := source ▸ ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
   exact False.elim (no_prefixed_trap (pre:=[]) (post:=[]) constant rfl full)
  case teeLocal i v isconst =>
   simp at member
   rw [←member] at isconst
   simp [isConst] at isconst
  all_goals try (simp at member)
  all_goals simp_all
 case label store frame inner whole out after result final depth hole step filled refilled ih =>
  have context := (lfilled_Ind_Equivalent _ _ _ _).mp filled
  cases context with
  | lfilledBase before inner post beforeConst =>
   obtain ⟨x,y,xConst,_,same,tailEq⟩ := local_split_const_frame (X:=.basic (.getLocal index))
    rfl constant beforeConst (by simpa [List.append_assoc] using source.symm) step
   have empty : y=[] := (List.append_eq_nil_iff.mp tailEq.symm).1
   exact ih x xConst (by simpa [empty] using same)
  | lfilledRec depth before arity continuation hole post inner body beforeConst nested =>
   have found := first_values front (.basic (.getLocal index)) [] before (.label arity continuation body) post
    rfl rfl constant beforeConst (by simpa [List.append_assoc] using source.symm)
   cases found.2.1
 all_goals try (simp only [vToEList] at member)
 all_goals try (simp at member)
 all_goals simp_all [vToEList]

/-- Constants preceding a real local read do not change which local must exist.
The lookup is derived from the actual reduction, not assumed from a frame shape. -/
theorem prefixed_lookup (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (front tail next : List AdministrativeInstruction) (prefixConst : constList front=true)
 (step : Reduce store frame (front++ .basic (.getLocal index)::tail) out after next) :
 ∃ value, frame.locs[index]?=some value := by
 rcases reduce_focus step with
  ⟨depth,hole,values,opcode,result,constant,nonconstant,leaf,filled,_⟩ |
  ⟨depth,hole,pre,post,constant,_,filled,_,_⟩
 · have same := focused_prefixed prefixConst constant nonconstant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
   subst opcode
   exact flat_local_lookup index leaf values constant rfl
 · exact False.elim (no_prefixed_trap prefixConst constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled))

/-- Actual local reads retain every preceding constant, the exact suffix and
store/frame, including the constant local3 before the application's local5 read. -/
theorem prefixed_read (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (front tail next : List AdministrativeInstruction) (prefixConst : constList front=true)
 (step : Reduce store frame (front++ .basic (.getLocal index)::tail) out after next) :
 ∃ value, frame.locs[index]?=some value ∧ out=store ∧ after=frame ∧
 next=front++ .basic (.const value)::tail := by
 obtain ⟨value,found⟩ := prefixed_lookup index store out frame after front tail next prefixConst step
 have known : Reduce store frame (front++ .basic (.getLocal index)::tail) store frame
  (front++ .basic (.const value)::tail) := by
  simpa using SectorLisp.WasmBridge.reduce_context (Reduce.getLocal found) front tail prefixConst
 rcases IrisWasm.reduce_det known step with equal | grow | trap
 · simp only [Prod.mk.injEq] at equal
   exact ⟨value,found,equal.1.symm,equal.2.1.symm,equal.2.2.symm⟩
 · obtain ⟨memory,depth,impossible⟩ := grow
   rw [first_instr_const _ _ prefixConst] at impossible
   simp [firstInstr,firstInstrInstr,findFirstSome] at impossible
 · obtain ⟨depth,_,_,impossible,_⟩ := trap
   rw [first_instr_const _ _ prefixConst] at impossible
   simp [firstInstr,firstInstrInstr,findFirstSome] at impossible

/-- The actual application label does not alter a constant-prefixed local read. -/
theorem labeled_prefixed_read (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (front tail next : List AdministrativeInstruction) (prefixConst : constList front=true)
 (step : Reduce store frame [.label 1 [] (front++ .basic (.getLocal index)::tail)] out after next) :
 ∃ value, frame.locs[index]?=some value ∧ out=store ∧ after=frame ∧
 next=[.label 1 [] (front++ .basic (.const value)::tail)] := by
 have absent : toVal (front++ .basic (.getLocal index)::tail)=none := by
  exact to_val_None_prepend_const front _ prefixConst (by simp [toVal,toValInstr,mergeValuesList])
 obtain ⟨inner,shape,actual⟩ := reduce_det_label_nil absent step
 obtain ⟨value,found,sameStore,sameFrame,sameCode⟩ := prefixed_read index store out frame after front tail inner prefixConst actual
 exact ⟨value,found,sameStore,sameFrame,by simpa [sameCode] using shape⟩

/-- Every actual browser step at a labeled, constant-prefixed local read is its
exact internal read. No typed-host reply competes at that opcode. -/
theorem browser_labeled_prefixed_read (index : Nat) (b : HostBindings) (store : StoreRecord)
 (frame : Frame) (world : HostWorld) (front tail : List AdministrativeInstruction)
 (prefixConst : constList front=true) (action : BrowserAction) (current : BrowserConfig)
 (step : BrowserStep b action ⟨store,frame,[.label 1 [] (front++ .basic (.getLocal index)::tail)],world⟩ current) :
 ∃ value, frame.locs[index]?=some value ∧ action=.internal ∧
 current=⟨store,frame,[.label 1 [] (front++ .basic (.const value)::tail)],world⟩ := by
 cases step with
 | internal actual =>
  obtain ⟨value,found,rfl,rfl,rfl⟩ := labeled_prefixed_read index _ _ _ _ _ _ _ prefixConst actual
  exact ⟨value,found,rfl,rfl⟩
 | host pending response =>
  have absent : toVal [.label 1 [] (front++ .basic (.getLocal index)::tail)]=none := by
   have inner : toVal (front++ .basic (.getLocal index)::tail)=none :=
    to_val_None_prepend_const front _ prefixConst (by simp [toVal,toValInstr,mergeValuesList])
   exact to_val_None_label 1 [] _ inner
  rw [absent] at pending
  contradiction

end SectorLisp.WasmBridge.CollectorLocalRead
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.reduce_lookup
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.missing_lookup_no_reduce
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.reduce_read
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.labeled_lookup
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.labeled_read
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.browser_labeled_read
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.prefixed_lookup
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.prefixed_read
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.labeled_prefixed_read
#print axioms SectorLisp.WasmBridge.CollectorLocalRead.browser_labeled_prefixed_read
