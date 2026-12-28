import SectorLispWasm.ApplicationChildReturn
namespace SectorLisp.WasmBridge.CollectorLocalWrite
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude

private theorem focused_prefixed {index depth : Nat} {hole : Lholed}
 {front values tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
 (prefixConst : constList front=true) (constant : constList values=true) (nonconstant : isConst opcode=false)
 (filled : LfilledInd depth hole (values++[opcode]) (front++ .basic (.setLocal index)::tail)) :
 opcode=.basic (.setLocal index) := by
 generalize sourceEq : front++ .basic (.setLocal index)::tail=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have allConst : constList (pre++values)=true := by
   simpa only [constList,List.all_append,Bool.and_eq_true] using And.intro preConst constant
  have found := first_values front (.basic (.setLocal index)) tail (pre++values) opcode post
   rfl nonconstant prefixConst allConst (by simpa [List.append_assoc] using sourceEq)
  exact found.2.1.symm
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have found := first_values front (.basic (.setLocal index)) tail pre (.label arity continuation inner) post
   rfl rfl prefixConst preConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1

private theorem no_prefixed_trap {index depth : Nat} {hole : Lholed}
 {front pre post tail : List AdministrativeInstruction}
 (prefixConst : constList front=true) (constant : constList pre=true)
 (filled : LfilledInd depth hole (pre++[.trap]++post) (front++ .basic (.setLocal index)::tail)) : False := by
 generalize sourceEq : front++ .basic (.setLocal index)::tail=whole at filled
 cases filled with
 | lfilledBase before code after beforeConst =>
  have allConst : constList (before++pre)=true := by
   simpa only [constList,List.all_append,Bool.and_eq_true] using And.intro beforeConst constant
  have found := first_values front (.basic (.setLocal index)) tail (before++pre) .trap (post++after)
   rfl rfl prefixConst allConst (by simpa [List.append_assoc] using sourceEq)
  cases found.2.1
 | lfilledRec depth before arity continuation hole after code inner beforeConst nested =>
  have found := first_values front (.basic (.setLocal index)) tail before (.label arity continuation inner) after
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
 (constant : constList code=true) : .basic (.setLocal index)∉code := by
 intro member
 exact not_mem_const constant member rfl
private theorem values_local_not_mem (index : Nat) (values : List Wasm.Value) :
 .basic (.setLocal index)∉vToEList values := by simp [vToEList]

private theorem flat_local_lookup (index : Nat) {store out : StoreRecord} {frame after : Frame}
 {code next : List AdministrativeInstruction} (actual : Reduce store frame code out after next) :
 ∀ front, constList front=true → code=front++[.basic (.setLocal index)] →
 index<frame.locs.length := by
 induction actual
 all_goals intro front constant source
 all_goals have member := source.symm ▸ (List.mem_append_right front (List.mem_cons_self (a:=AdministrativeInstruction.basic (.setLocal index)) (l:=[])))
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
   obtain ⟨x,y,xConst,_,same,tailEq⟩ := local_split_const_frame (X:=.basic (.setLocal index))
    rfl constant beforeConst (by simpa [List.append_assoc] using source.symm) step
   have empty : y=[] := (List.append_eq_nil_iff.mp tailEq.symm).1
   exact ih x xConst (by simpa [empty] using same)
  | lfilledRec depth before arity continuation hole post inner body beforeConst nested =>
   have found := first_values front (.basic (.setLocal index)) [] before (.label arity continuation body) post
    rfl rfl constant beforeConst (by simpa [List.append_assoc] using source.symm)
   cases found.2.1
 all_goals try (simp only [vToEList] at member)
 all_goals try (simp at member)
 all_goals simp_all [vToEList]

/-- Every actual setLocal step supplies its slot bound. The passive suffix is
arbitrary; no initial local-presence or successful-child premise is introduced. -/
theorem bound (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (front tail next : List AdministrativeInstruction) (prefixConst : constList front=true)
 (step : Reduce store frame (front++ .basic (.setLocal index)::tail) out after next) :
 index<frame.locs.length := by
 rcases reduce_focus step with
  ⟨depth,hole,values,opcode,result,constant,nonconstant,leaf,filled,_⟩ |
  ⟨depth,hole,pre,post,constant,_,filled,_,_⟩
 · have same := focused_prefixed prefixConst constant nonconstant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
   subst opcode
   exact flat_local_lookup index leaf values constant rfl
 · exact False.elim (no_prefixed_trap prefixConst constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled))


/-- The actual one-value assignment preserves store/world and its exact tail;
the slot bound and written frame are conclusions of that supplied reduction. -/
theorem reduce_write (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (value : Wasm.Value) (tail next : List AdministrativeInstruction)
 (actual : Reduce store frame (.basic (.const value)::.basic (.setLocal index)::tail) out after next) :
 index<frame.locs.length ∧ out=store ∧ after=setLocalFrame frame index value ∧ next=tail := by
 have slot := bound index store out frame after [.basic (.const value)] tail next rfl actual
 have known : Reduce store frame (.basic (.const value)::.basic (.setLocal index)::tail)
  store (setLocalFrame frame index value) tail := by
  simpa using SectorLisp.WasmBridge.reduce_append (Reduce.setLocal (f:=frame) (s:=store) (i:=index) (f':=setLocalFrame frame index value) (v:=value) rfl slot rfl) tail
 rcases reduce_det known actual with equal | grow | trap
 · simp only [Prod.mk.injEq] at equal
   exact ⟨slot,equal.1.symm,equal.2.1.symm,equal.2.2.symm⟩
 · obtain ⟨_,_,impossible⟩ := grow
   simp [firstInstr,firstInstrInstr,findFirstSome] at impossible
 · obtain ⟨_,_,_,impossible,_⟩ := trap
   simp [firstInstr,firstInstrInstr,findFirstSome] at impossible

/-- The application-label assignment derives the same bound and exact write. -/
theorem labeled_write (index : Nat) (store out : StoreRecord) (frame after : Frame)
 (value : Wasm.Value) (tail next : List AdministrativeInstruction)
 (actual : Reduce store frame [.label 1 [] (.basic (.const value)::.basic (.setLocal index)::tail)] out after next) :
 index<frame.locs.length ∧ out=store ∧ after=setLocalFrame frame index value ∧ next=[.label 1 [] tail] := by
 obtain ⟨inner,shape,inside⟩ := reduce_det_label_nil
  (by simp [toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine]) actual
 obtain ⟨slot,sameStore,sameFrame,sameCode⟩ := reduce_write index store out frame after value tail inner inside
 exact ⟨slot,sameStore,sameFrame,by simpa [sameCode] using shape⟩

/-- Every actual browser assignment is the exact internal write, including the
slot bound as a conclusion. Host or grow behavior in the prior child is unrestricted. -/
theorem browser_write (index : Nat) (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (value : Wasm.Value) (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,[.label 1 [] (.basic (.const value)::.basic (.setLocal index)::tail)],world⟩ current) :
 index<frame.locs.length ∧ action=.internal ∧ current=⟨store,setLocalFrame frame index value,[.label 1 [] tail],world⟩ := by
 cases actual with
 | internal actual =>
  obtain ⟨slot,rfl,rfl,rfl⟩ := labeled_write index _ _ _ _ value tail _ actual
  exact ⟨slot,rfl,rfl⟩
 | host pending response =>
  have absent : toVal [.label 1 [] (.basic (.const value)::.basic (.setLocal index)::tail)]=none := by
   simp [toVal,toValInstr,mergeValuesList,mergeValues,valNotValCombine]
  rw [absent] at pending
  contradiction

/-- The SAME actual browser write stores its consumed value in the derived slot. -/
theorem browser_slot (index : Nat) (b : HostBindings) (store : StoreRecord) (frame : Frame) (world : HostWorld)
 (value : Wasm.Value) (tail : List AdministrativeInstruction) (action : BrowserAction) (current : BrowserConfig)
 (actual : BrowserStep b action ⟨store,frame,[.label 1 [] (.basic (.const value)::.basic (.setLocal index)::tail)],world⟩ current) :
 current.frame.locs[index]?=some value := by
 obtain ⟨slot,_,rfl⟩ := browser_write index b store frame world value tail action current actual
 exact List.getElem?_set_self slot
end SectorLisp.WasmBridge.CollectorLocalWrite
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.bound
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.reduce_write
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.labeled_write
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.browser_write
#print axioms SectorLisp.WasmBridge.CollectorLocalWrite.browser_slot
