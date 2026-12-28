import SectorLispWasm.ApplicationEvlisHistory
namespace SectorLisp.WasmBridge.ApplicationChildExit
open Wasm IrisWasm JournalFrameOrigins

/-- A direct collector source is filled only through labels, never child locals. -/
theorem direct_source {frame after : Frame} {code next : List AdministrativeInstruction}
 (direct : CollectInvokeOwners.DirectInvoke16 frame code after next) :
 ∃ args depth hole, LfilledInd depth hole (vToEList args++[.invoke 16]) code := by
 induction direct with
 | leaf created args arity body =>
  exact ⟨args,0,.base [] [],by simpa using LfilledInd.lfilledBase [] (vToEList args++[.invoke 16]) [] rfl⟩
 | context filled refilled inner ih =>
  obtain ⟨args,depth,hole,source⟩ := ih
  obtain ⟨combined,whole⟩ := lfilled_trans ((lfilled_Ind_Equivalent _ _ _ _).mpr source)
   ((lfilled_Ind_Equivalent _ _ _ _).mpr filled)
  exact ⟨args,_,combined,(lfilled_Ind_Equivalent _ _ _ _).mp whole⟩

private theorem prefix_nil {front rest tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
 (constant : constList front=true) (other : isConst opcode=false) (source : front++rest=opcode::tail) : front=[] := by
 cases front with
 | nil => rfl
 | cons head rest =>
  have headConst : isConst head=true := by
   have parts : isConst head=true ∧ constList rest=true := by simpa [constList] using constant
   exact parts.1
  have headEq : head=opcode := by simpa using congrArg List.head? source
  rw [headEq,other] at headConst
  contradiction

private theorem no_filled_child {arity depth : Nat} {child : Frame} {hole : Lholed}
 {body values tail : List AdministrativeInstruction}
 (constant : constList values=true)
 (filled : LfilledInd depth hole (values++[.invoke 16]) (.local arity child body::tail)) : False := by
 generalize sourceEq : .local arity child body::tail=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have preNil := prefix_nil preConst rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  have valuesNil := prefix_nil constant rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst values
  have impossible := congrArg List.head? sourceEq
  simp at impossible
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have preNil := prefix_nil preConst rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  have impossible := congrArg List.head? sourceEq
  simp at impossible

/-- A direct collector in this caller cannot be active behind a head child. -/
theorem no_direct_child (caller after child : Frame) (arity : Nat)
 (body tail next : List AdministrativeInstruction)
 (direct : CollectInvokeOwners.DirectInvoke16 caller (.local arity child body::tail) after next) : False := by
 obtain ⟨args,depth,hole,filled⟩ := direct_source direct
 exact no_filled_child (v_to_e_is_const_list args) filled

/-- The application label cannot expose this caller's collector while its child
is still active, even if a nested child itself invokes a collector. -/
theorem no_direct_labeled_child (caller after child : Frame) (arity : Nat)
 (body tail next : List AdministrativeInstruction)
 (direct : CollectInvokeOwners.DirectInvoke16 caller [.label 1 [] (.local arity child body::tail)] after next) : False := by
 obtain ⟨args,depth,hole,filled⟩ := direct_source direct
 generalize sourceEq : [AdministrativeInstruction.label 1 [] (.local arity child body::tail)]=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have preNil := prefix_nil preConst rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  have argsNil := prefix_nil (v_to_e_is_const_list args) rfl (by simpa [List.append_assoc] using sourceEq.symm)
  have impossible := congrArg List.head? sourceEq
  rw [argsNil] at impossible
  simp at impossible
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have preNil := prefix_nil preConst rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  simp only [List.nil_append,List.cons_append,List.cons.injEq] at sourceEq
  obtain ⟨headEq,_⟩ := sourceEq
  cases headEq
  exact no_filled_child (v_to_e_is_const_list args) nested

/-- Concatenate two actual projected histories without changing parent records. -/
theorem append {b : HostBindings} {first second : List StepRecord} {initial middle current : BrowserConfig}
 (front : JournalScopeHistory.ProjectedRun b first initial middle)
 (back : JournalScopeHistory.ProjectedRun b second middle current) :
 JournalScopeHistory.ProjectedRun b (first++second) initial current := by
 induction back with
 | refl c => simpa using front
 | tail path step projected ih => simpa [List.append_assoc] using JournalScopeHistory.ProjectedRun.tail (ih front) step projected

/-- The SAME supplied history to an owned direct16 endpoint contains an actual
child completion record. All prior records project both to the caller and child;
its declared-arity values OR trap are retained without assuming child success. -/
theorem projected_exit (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (arity : Nat) (body tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (after : Frame) (next : List AdministrativeInstruction)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩ current)
 (direct : CollectInvokeOwners.DirectInvoke16 current.frame current.code after next) :
 ∃ pre record rest out childEnd bodyEnd endWorld result,
 records=pre++record::rest ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,child,body,world⟩ ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] result],endWorld⟩ ∧
 JournalScopeHistory.Projection record .internal
  ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] result],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,caller,[.label 1 [] result],endWorld⟩ current ∧
 ((∃ values, constList values=true ∧ values.length=arity ∧ result=values++tail) ∨ result=.trap::tail) := by
 induction records generalizing store child body world with
 | nil =>
  rcases run.uncons with ⟨_,equal⟩ | ⟨record,rest,middle,action,impossible,_⟩
  · subst current
    exact False.elim (no_direct_labeled_child caller after child arity body tail next direct)
  · simp at impossible
 | cons first records ih =>
  rcases run.uncons with ⟨impossible,_⟩ | ⟨record,rest,middle,action,equal,actual,projected,back⟩
  · simp at impossible
  · obtain ⟨rfl,rfl⟩ := List.cons.inj equal
    rcases middle with ⟨out,frameNext,codeNext,nextWorld⟩
    obtain ⟨sameFrame,cases⟩ := ApplicationChildBarrier.browser_labeled_child_cases b store caller child world arity body tail
     action ⟨out,frameNext,codeNext,nextWorld⟩ actual
    simp only at sameFrame
    subst frameNext
    rcases cases with ⟨values,rfl,constant,length,rfl,rfl,rfl⟩ |
     ⟨rfl,rfl,rfl,rfl⟩ | ⟨childNext,bodyNext,rfl,childStep⟩
    · exact ⟨[],first,records,_,child,body,_,values++tail,rfl,.refl _,.refl _,actual,projected,back,
       .inl ⟨values,constant,length,rfl⟩⟩
    · exact ⟨[],first,records,_,child,body,_,.trap::tail,rfl,.refl _,.refl _,actual,projected,back,.inr rfl⟩
    · obtain ⟨pre,last,rest,finalStore,childEnd,bodyEnd,endWorld,result,split,parentPrefix,childPrefix,
       exitActual,exitProjection,suffix,returned⟩ := ih out childNext nextWorld bodyNext back
      have childProjected := ApplicationChildBarrier.child_projection first action store out caller child childNext world nextWorld
       arity body bodyNext tail projected
      have parentOne : JournalScopeHistory.ProjectedRun b [first]
       ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩
       ⟨out,caller,[.label 1 [] (.local arity childNext bodyNext::tail)],nextWorld⟩ := .tail (.refl _) actual projected
      have childOne : JournalScopeHistory.ProjectedRun b [first] ⟨store,child,body,world⟩
       ⟨out,childNext,bodyNext,nextWorld⟩ := .tail (.refl _) childStep childProjected
      exact ⟨first::pre,last,rest,finalStore,childEnd,bodyEnd,endWorld,result,by simp [split],
       by simpa using append parentOne parentPrefix,by simpa using append childOne childPrefix,
       exitActual,exitProjection,suffix,returned⟩
end SectorLisp.WasmBridge.ApplicationChildExit
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.direct_source
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.no_direct_child
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.no_direct_labeled_child
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.append
#print axioms SectorLisp.WasmBridge.ApplicationChildExit.projected_exit
