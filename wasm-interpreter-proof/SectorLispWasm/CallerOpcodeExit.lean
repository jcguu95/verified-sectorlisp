import SectorLispWasm.ApplicationTrapHistory
namespace SectorLisp.WasmBridge.CallerOpcodeExit
open Wasm IrisWasm JournalFrameOrigins

/-- A current caller opcode located through labels only. Child local scopes are
excluded, so a nested child's opcode cannot witness this predicate. -/
def Source (opcode : BasicInstruction) (code : List AdministrativeInstruction) : Prop :=
 ∃ values depth hole, constList values=true ∧
  LfilledInd depth hole (values++[.basic opcode]) code

/-- The exact caller-owned source determines the first instruction. -/
theorem Source.first {opcode : BasicInstruction} {code : List AdministrativeInstruction}
 (nonconstant : isConst (.basic opcode)=false) (owned : Source opcode code) :
 ∃ depth, firstInstr code=some (.basic opcode,depth) := by
 obtain ⟨values,depth,hole,constant,filled⟩ := owned
 have first : firstInstr (values++[.basic opcode])=some (.basic opcode,0) := by
  rw [first_instr_const _ _ constant]
  cases opcode <;> simp_all [isConst,firstInstr,firstInstrInstr,findFirstSome]
 have located := starts_with_lfilled (.basic opcode) 0 _ depth hole _ first
  ((lfilled_Ind_Equivalent _ _ _ _).mpr filled)
 exact ⟨depth,by simpa using located⟩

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

private theorem no_filled_child {opcode : BasicInstruction} {arity depth : Nat} {child : Frame} {hole : Lholed}
 {body values tail : List AdministrativeInstruction}
 (constant : constList values=true)
 (filled : LfilledInd depth hole (values++[.basic opcode]) (.local arity child body::tail)) : False := by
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

/-- A caller-owned opcode cannot be exposed behind an active head child. -/
theorem no_child (opcode : BasicInstruction) (child : Frame) (arity : Nat)
 (body tail : List AdministrativeInstruction)
 (owned : Source opcode (.local arity child body::tail)) : False := by
 obtain ⟨values,depth,hole,constant,filled⟩ := owned
 exact no_filled_child constant filled

/-- Labels alone cannot expose a caller-owned opcode while a child is active. -/
theorem no_labeled_child (opcode : BasicInstruction) (child : Frame) (arity : Nat)
 (body tail : List AdministrativeInstruction)
 (owned : Source opcode [.label 1 [] (.local arity child body::tail)]) : False := by
 obtain ⟨values,depth,hole,constant,filled⟩ := owned
 generalize sourceEq : [AdministrativeInstruction.label 1 [] (.local arity child body::tail)]=whole at filled
 cases filled with
 | lfilledBase pre code post preConst =>
  have preNil := prefix_nil preConst rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  have valuesNil := prefix_nil constant rfl (by simpa [List.append_assoc] using sourceEq.symm)
  have impossible := congrArg List.head? sourceEq
  rw [valuesNil] at impossible
  simp at impossible
 | lfilledRec depth pre arity continuation hole post code inner preConst nested =>
  have preNil := prefix_nil preConst rfl (by simpa [List.append_assoc] using sourceEq.symm)
  subst pre
  simp only [List.nil_append,List.cons_append,List.cons.injEq] at sourceEq
  obtain ⟨headEq,_⟩ := sourceEq
  cases headEq
  exact no_filled_child constant nested

/-- The SAME supplied history to a caller-owned opcode contains an actual
child completion. Nested child opcodes cannot replace this endpoint. The actual
parent/child prefixes, completion record and values OR trap are retained. -/
theorem projected_exit (opcode : BasicInstruction) (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (arity : Nat) (body tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)

 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩ current)
 (owned : Source opcode current.code) :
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
    exact False.elim (no_labeled_child opcode child arity body tail owned)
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
       by simpa using ApplicationChildExit.append parentOne parentPrefix,by simpa using ApplicationChildExit.append childOne childPrefix,
       exitActual,exitProjection,suffix,returned⟩

/-- A trapped suffix cannot reach a caller-owned nonconstant basic opcode. -/
theorem no_trapped_source {opcode : BasicInstruction} {code : List AdministrativeInstruction}
 (nonconstant : isConst (.basic opcode)=false)
 (trapped : ApplicationTrapHistory.Trapped code) (owned : Source opcode code) : False := by
 obtain ⟨trapDepth,trapFirst⟩ := trapped.first
 obtain ⟨opcodeDepth,opcodeFirst⟩ := owned.first nonconstant
 rw [trapFirst] at opcodeFirst
 simp at opcodeFirst

/-- At this SAME caller-owned endpoint, completion must return the declared
arity of constants. Failure is excluded by the actual suffix, not assumed. -/
theorem projected_values (opcode : BasicInstruction) (nonconstant : isConst (.basic opcode)=false)
 (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (arity : Nat) (body tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩ current)
 (owned : Source opcode current.code) :
 ∃ pre record rest out childEnd bodyEnd endWorld values,
 records=pre++record::rest ∧ constList values=true ∧ values.length=arity ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,caller,[.label 1 [] (.local arity child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,child,body,world⟩ ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (values++tail)],endWorld⟩ ∧
 JournalScopeHistory.Projection record .internal
  ⟨out,caller,[.label 1 [] (.local arity childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] (values++tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,caller,[.label 1 [] (values++tail)],endWorld⟩ current := by
 obtain ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,result,split,parentPrefix,childPrefix,actual,projected,suffix,cases⟩ :=
  projected_exit opcode b store caller child world arity body tail records current run owned
 rcases cases with ⟨values,constant,length,rfl⟩ | rfl
 · exact ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,values,split,constant,length,parentPrefix,childPrefix,
    actual,projected,suffix⟩
 · exact False.elim (no_trapped_source nonconstant
    ((ApplicationTrapHistory.Trapped.labeled [] tail rfl).run suffix.to_browser_run) owned)

/-- A zero-result child (including require) has an actual empty return before
the SAME caller-owned opcode; no future child-success premise is supplied. -/
theorem projected_void (opcode : BasicInstruction) (nonconstant : isConst (.basic opcode)=false)
 (b : HostBindings) (store : StoreRecord) (caller child : Frame) (world : HostWorld)
 (body tail : List AdministrativeInstruction) (records : List StepRecord) (current : BrowserConfig)
 (run : JournalScopeHistory.ProjectedRun b records ⟨store,caller,[.label 1 [] (.local 0 child body::tail)],world⟩ current)
 (owned : Source opcode current.code) :
 ∃ pre record rest out childEnd bodyEnd endWorld,
 records=pre++record::rest ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,caller,[.label 1 [] (.local 0 child body::tail)],world⟩
  ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b pre ⟨store,child,body,world⟩ ⟨out,childEnd,bodyEnd,endWorld⟩ ∧
 BrowserStep b .internal ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] tail],endWorld⟩ ∧
 JournalScopeHistory.Projection record .internal
  ⟨out,caller,[.label 1 [] (.local 0 childEnd bodyEnd::tail)],endWorld⟩
  ⟨out,caller,[.label 1 [] tail],endWorld⟩ ∧
 JournalScopeHistory.ProjectedRun b rest ⟨out,caller,[.label 1 [] tail],endWorld⟩ current := by
 obtain ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,values,split,constant,length,parentPrefix,childPrefix,actual,projected,suffix⟩ :=
  projected_values opcode nonconstant b store caller child world 0 body tail records current run owned
 have empty : values=[] := List.eq_nil_of_length_eq_zero length
 subst values
 exact ⟨pre,record,rest,out,childEnd,bodyEnd,endWorld,split,parentPrefix,childPrefix,actual,projected,suffix⟩

theorem count_write_source (value : Wasm.Value) (tail : List AdministrativeInstruction) :
 Source (.setGlobal 1) [.label 1 [] (.basic (.const value)::.basic (.setGlobal 1)::tail)] := by
 refine ⟨[.basic (.const value)],1,.rec_ [] 1 [] (.base [] tail) [],rfl,?_⟩
 simpa using LfilledInd.lfilledRec 0 [] 1 [] (.base [] tail) []
  [.basic (.const value),.basic (.setGlobal 1)] _ rfl
  (LfilledInd.lfilledBase [] [.basic (.const value),.basic (.setGlobal 1)] tail rfl)

end SectorLisp.WasmBridge.CallerOpcodeExit
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.Source.first
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.no_child
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.no_labeled_child
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.projected_exit
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.no_trapped_source
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.projected_values
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.projected_void
#print axioms SectorLisp.WasmBridge.CallerOpcodeExit.count_write_source
