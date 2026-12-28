import SectorLispWasm.JournalScopeHistory
import IrisWasm.Helpers.IrisWasmDeterm
namespace SectorLisp.WasmBridge.ApplicationChildBarrier
open Wasm IrisWasm IrisWasm.Helpers.ReduceDetPrelude

private theorem const_prefix_nil {arity : Nat} {child : Frame}
 {body pre rest tail : List AdministrativeInstruction} (constant : constList pre=true)
 (source : pre++rest=.local arity child body::tail) : pre=[] := by
 cases pre with
 | nil => rfl
 | cons head rest =>
  have headConst : isConst head=true := by
   have parts : isConst head=true ∧ constList rest=true := by simpa [constList] using constant
   exact parts.1
  have headEq : head=.local arity child body := by simpa using congrArg List.head? source
  simp [headEq,isConst] at headConst

private theorem focused_child {arity depth : Nat} {child : Frame} {hole : Lholed}
 {body values tail : List AdministrativeInstruction} {opcode : AdministrativeInstruction}
 (constant : constList values=true)
 (filled : LfilledInd depth hole (values++[opcode]) (.local arity child body::tail)) :
 depth=0 ∧ hole=.base [] tail ∧ values=[] ∧ opcode=.local arity child body := by
 generalize sourceEq : .local arity child body::tail=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have preNil := const_prefix_nil preConst (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  have valuesNil := const_prefix_nil constant (by simpa [List.append_assoc] using sourceEq.symm)
  subst values
  obtain ⟨rfl,rfl⟩ := List.cons.inj sourceEq
  exact ⟨rfl,rfl,rfl,rfl⟩
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have preNil := const_prefix_nil preConst (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  have impossible := congrArg List.head? sourceEq
  simp at impossible

private theorem no_child_head_trap {arity depth : Nat} {child : Frame} {hole : Lholed}
 {body pre post tail : List AdministrativeInstruction} (constant : constList pre=true)
 (filled : LfilledInd depth hole (pre++[.trap]++post) (.local arity child body::tail)) : False := by
 generalize sourceEq : .local arity child body::tail=whole at filled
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

/-- A real Core step with a child local at the head must reduce that child local.
It cannot execute the passive application suffix or change its context. -/
theorem reduce_head_child (store out : StoreRecord) (caller after child : Frame) (arity : Nat)
 (body tail next : List AdministrativeInstruction)
 (step : Reduce store caller (.local arity child body::tail) out after next) :
 ∃ result, Reduce store caller [.local arity child body] out after result ∧ next=result++tail := by
 rcases reduce_focus step with
  ⟨depth,hole,values,opcode,result,constant,_,leaf,filled,refilled⟩ |
  ⟨depth,hole,pre,post,constant,_,filled,_,_⟩
 · obtain ⟨rfl,rfl,rfl,rfl⟩ := focused_child constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
   exact ⟨result,leaf,by simpa [lfilled,lfill,constList] using refilled⟩
 · exact False.elim (no_child_head_trap constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled))

/-- Classify the actual child step: a real result of the declared arity, trap,
or an arbitrary actual child reduction. Both growth outcomes are retained. -/
theorem reduce_child_cases (store out : StoreRecord) (caller after child : Frame) (arity : Nat)
 (body tail next : List AdministrativeInstruction)
 (step : Reduce store caller (.local arity child body::tail) out after next) :
 after=caller ∧
 ((∃ values, constList values=true ∧ values.length=arity ∧ out=store ∧ next=values++tail) ∨
  (out=store ∧ next=.trap::tail) ∨
  ∃ childAfter bodyNext, Reduce store child body out childAfter bodyNext ∧
   next=.local arity childAfter bodyNext::tail) := by
 obtain ⟨result,actual,equal⟩ := reduce_head_child store out caller after child arity body tail next step
 rcases inv_local actual with ⟨rfl,rfl,returned⟩ | ⟨childAfter,bodyNext,inner,rfl,rfl⟩
 · refine ⟨rfl,?_⟩
   rcases returned with ⟨constant,length,rfl⟩ | ⟨rfl,rfl⟩ | ⟨depth,hole,values,constant,length,filled,rfl⟩
   · exact .inl ⟨_,constant,length,rfl,equal⟩
   · exact .inr (.inl ⟨rfl,equal⟩)
   · exact .inl ⟨_,constant,length,rfl,equal⟩
 · exact ⟨rfl,.inr (.inr ⟨childAfter,bodyNext,inner,equal⟩)⟩

/-- The typed host context at a head child has that exact outer child local and
passive suffix. Resumption changes only its inner body and store/world. -/
theorem host_child_context (arity : Nat) (child : Frame) (body tail : List AdministrativeInstruction)
 (hole : Llholed) (tf : FunctionType) (index : Nat) (args : List Wasm.Value)
 (source : llfill hole [.callHost tf (.hostfuncidx index) args]=.local arity child body::tail) :
 ∃ inner, hole=.local [] arity child inner tail ∧
 body=llfill inner [.callHost tf (.hostfuncidx index) args] := by
 cases hole with
 | base pre post => cases pre <;> simp [llfill,vToEList] at source
 | label pre n continuation inner post => cases pre <;> simp [llfill,vToEList] at source
 | «local» pre n frame inner post =>
  cases pre with
  | nil =>
   simp only [llfill,vToEList,List.map_nil,List.nil_append,
    List.cons.injEq,AdministrativeInstruction.local.injEq] at source
   obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := source
   exact ⟨inner,rfl,rfl⟩
  | cons first rest => simp [llfill,vToEList] at source

/-- Every actual Core or typed-host step preserves the parent caller frame.
The surviving-child case contains the SAME action as a real child BrowserStep. -/
theorem browser_child_cases (b : HostBindings) (store : StoreRecord) (caller child : Frame)
 (world : HostWorld) (arity : Nat) (body tail : List AdministrativeInstruction)
 (action : BrowserAction) (current : BrowserConfig)
 (step : BrowserStep b action ⟨store,caller,.local arity child body::tail,world⟩ current) :
 current.frame=caller ∧
 ((∃ values, action=.internal ∧ constList values=true ∧ values.length=arity ∧
   current.store=store ∧ current.world=world ∧ current.code=values++tail) ∨
  (action=.internal ∧ current.store=store ∧ current.world=world ∧ current.code=.trap::tail) ∨
  ∃ childAfter bodyNext, current.code=.local arity childAfter bodyNext::tail ∧
   BrowserStep b action ⟨store,child,body,world⟩ ⟨current.store,childAfter,bodyNext,current.world⟩) := by
 cases step with
 | internal actual =>
  obtain ⟨rfl,cases⟩ := reduce_child_cases _ _ _ _ _ _ _ _ _ actual
  refine ⟨rfl,?_⟩
  rcases cases with ⟨values,constant,length,rfl,equal⟩ | ⟨rfl,equal⟩ | ⟨childAfter,bodyNext,inner,equal⟩
  · exact .inl ⟨values,rfl,constant,length,rfl,rfl,equal⟩
  · exact .inr (.inl ⟨rfl,rfl,rfl,equal⟩)
  · exact .inr (.inr ⟨childAfter,bodyNext,equal,.internal inner⟩)
 | @host store caller code world tf index args hole reply pending response =>
  have source : llfill hole [.callHost tf (.hostfuncidx index) args]=.local arity child body::tail :=
   of_to_val _ _ pending
  obtain ⟨inner,rfl,equal⟩ := host_child_context arity child body tail hole tf index args source
  have actual : BrowserStep b (.host tf index args reply.store reply.values) ⟨store,child,body,world⟩
   ⟨reply.store,child,llfill inner (vToEList reply.values),reply.world⟩ := by
   apply BrowserStep.host _ response
   rw [equal]
   exact to_of_val (.callHostV tf (.hostfuncidx index) args inner)
  exact ⟨rfl,.inr (.inr ⟨child,llfill inner (vToEList reply.values),rfl,actual⟩)⟩

/-- A real Core step under the application label still acts in its body. Child
control flow cannot turn into a branch of this parent label. -/
theorem reduce_labeled_child (store out : StoreRecord) (caller after child : Frame) (arity : Nat)
 (body tail next : List AdministrativeInstruction)
 (step : Reduce store caller [.label 1 [] (.local arity child body::tail)] out after next) :
 ∃ inner, Reduce store caller (.local arity child body::tail) out after inner ∧ next=[.label 1 [] inner] := by
 rcases inv_label step with ⟨rfl,rfl,escaped⟩ | ⟨inner,actual,equal⟩
 · rcases escaped with ⟨constant,equal⟩ | ⟨equal,result⟩ | ⟨depth,hole,values,constant,length,filled,equal⟩
   · simp [constList,isConst] at constant
   · cases equal
   · obtain ⟨_,_,_,impossible⟩ := focused_child constant ((lfilled_Ind_Equivalent _ _ _ _).mp filled)
     cases impossible
 · exact ⟨inner,actual,equal⟩

private theorem host_label_context (body : List AdministrativeInstruction)
 (hole : Llholed) (tf : FunctionType) (index : Nat) (args : List Wasm.Value)
 (source : llfill hole [.callHost tf (.hostfuncidx index) args]=[.label 1 [] body]) :
 ∃ inner, hole=.label [] 1 [] inner [] ∧ body=llfill inner [.callHost tf (.hostfuncidx index) args] := by
 cases hole with
 | base pre post => cases pre <;> simp [llfill,vToEList] at source
 | «local» pre n frame inner post => cases pre <;> simp [llfill,vToEList] at source
 | label pre n continuation inner post =>
  cases pre with
  | nil =>
   simp only [llfill,vToEList,List.map_nil,List.nil_append,
    List.cons.injEq,AdministrativeInstruction.label.injEq] at source
   obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := source
   exact ⟨inner,rfl,rfl⟩
  | cons first rest => simp [llfill,vToEList] at source

/-- The actual application label and host child context retain both exact saved
contexts. No untrusted or chosen resumption replaces the pending boundary. -/
theorem host_labeled_child_context (arity : Nat) (child : Frame) (body tail : List AdministrativeInstruction)
 (hole : Llholed) (tf : FunctionType) (index : Nat) (args : List Wasm.Value)
 (source : llfill hole [.callHost tf (.hostfuncidx index) args]=[.label 1 [] (.local arity child body::tail)]) :
 ∃ inner, hole=.label [] 1 [] (.local [] arity child inner tail) [] ∧
 body=llfill inner [.callHost tf (.hostfuncidx index) args] := by
 obtain ⟨childHole,rfl,equal⟩ := host_label_context _ hole tf index args source
 obtain ⟨inner,rfl,bodyEq⟩ := host_child_context arity child body tail childHole tf index args equal.symm
 exact ⟨inner,rfl,bodyEq⟩

/-- Every actual application child step retains the parent caller and label.
It returns the actual declared-arity values, traps with the passive suffix, or
continues the SAME child BrowserStep, including both grow outcomes and typed hosts. -/
theorem browser_labeled_child_cases (b : HostBindings) (store : StoreRecord) (caller child : Frame)
 (world : HostWorld) (arity : Nat) (body tail : List AdministrativeInstruction)
 (action : BrowserAction) (current : BrowserConfig)
 (step : BrowserStep b action ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩ current) :
 current.frame=caller ∧
 ((∃ values, action=.internal ∧ constList values=true ∧ values.length=arity ∧
   current.store=store ∧ current.world=world ∧ current.code=[.label 1 [] (values++tail)]) ∨
  (action=.internal ∧ current.store=store ∧ current.world=world ∧ current.code=[.label 1 [] (.trap::tail)]) ∨
  ∃ childAfter bodyNext, current.code=[.label 1 [] (.local arity childAfter bodyNext::tail)] ∧
   BrowserStep b action ⟨store,child,body,world⟩ ⟨current.store,childAfter,bodyNext,current.world⟩) := by
 cases step with
 | internal actual =>
  obtain ⟨inner,inside,equal⟩ := reduce_labeled_child _ _ _ _ _ _ _ _ _ actual
  obtain ⟨rfl,cases⟩ := reduce_child_cases _ _ _ _ _ _ _ _ _ inside
  refine ⟨rfl,?_⟩
  rcases cases with ⟨values,constant,length,rfl,shape⟩ | ⟨rfl,shape⟩ | ⟨childAfter,bodyNext,childStep,shape⟩
  · exact .inl ⟨values,rfl,constant,length,rfl,rfl,by simpa [shape] using equal⟩
  · exact .inr (.inl ⟨rfl,rfl,rfl,by simpa [shape] using equal⟩)
  · exact .inr (.inr ⟨childAfter,bodyNext,by simpa [shape] using equal,.internal childStep⟩)
 | @host store caller code world tf index args hole reply pending response =>
  have source : llfill hole [.callHost tf (.hostfuncidx index) args]=[.label 1 [] (.local arity child body::tail)] :=
   of_to_val _ _ pending
  obtain ⟨inner,rfl,equal⟩ := host_labeled_child_context arity child body tail hole tf index args source
  have actual : BrowserStep b (.host tf index args reply.store reply.values) ⟨store,child,body,world⟩
   ⟨reply.store,child,llfill inner (vToEList reply.values),reply.world⟩ := by
   apply BrowserStep.host _ response
   rw [equal]
   exact to_of_val (.callHostV tf (.hostfuncidx index) args inner)
  exact ⟨rfl,.inr (.inr ⟨child,llfill inner (vToEList reply.values),rfl,actual⟩)⟩

/-- Project that SAME parent record through the saved application label and
child local. Actual stores/worlds/actions and the child source/result are kept. -/
theorem child_projection (record : JournalFrameOrigins.StepRecord) (action : BrowserAction)
 (store out : StoreRecord) (caller child childAfter : Frame) (world nextWorld : HostWorld) (arity : Nat)
 (body bodyNext tail : List AdministrativeInstruction)
 (projected : JournalScopeHistory.Projection record action
  ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local arity childAfter bodyNext::tail)],nextWorld⟩) :
 JournalScopeHistory.Projection record action ⟨store,child,body,world⟩ ⟨out,childAfter,bodyNext,nextWorld⟩ := by
 have source : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) []) [.local arity child body]
  [.label 1 [] (.local arity child body::tail)] := by
  simpa using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) [] [.local arity child body] _ rfl
   (LfilledInd.lfilledBase [] [.local arity child body] tail rfl)
 have result : LfilledInd 1 (.rec_ [] 1 [] (.base [] tail) []) [.local arity childAfter bodyNext]
  [.label 1 [] (.local arity childAfter bodyNext::tail)] := by
  simpa using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) [] [.local arity childAfter bodyNext] _ rfl
   (LfilledInd.lfilledBase [] [.local arity childAfter bodyNext] tail rfl)
 exact ⟨projected.1,projected.2.1,projected.2.2.1,projected.2.2.2.1,projected.2.2.2.2.1,
  .trans projected.2.2.2.2.2 (.trans (.label source result) .local)⟩

end SectorLisp.WasmBridge.ApplicationChildBarrier
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.reduce_head_child
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.reduce_child_cases
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.host_child_context
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.browser_child_cases
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.reduce_labeled_child
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.host_labeled_child_context
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.browser_labeled_child_cases
#print axioms SectorLisp.WasmBridge.ApplicationChildBarrier.child_projection
