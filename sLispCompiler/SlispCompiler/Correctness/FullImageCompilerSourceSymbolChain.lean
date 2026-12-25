import SlispCompiler.Correctness.FullImageReaderCompilerFootprintInvariant
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxHeartbeats 4000000
set_option maxRecDepth 262144
/- The actual frontend starts its appended namespace at478 after the real471
   LAMBDA record. Ordered source interning and arbitrary datum traversal retain
   that contiguous chain; no compiler success history or machine child is used.
   Aided by Muse Spark and Codex. -/
def CompilerSourceNameChain (start : Nat) : List (Nat × String) → Nat → Prop
  | [],finish => finish=start
  | (offset,name)::rest,finish => offset=start ∧ CompilerSourceNameChain (start+name.toUTF8.size+1) rest finish

def CompilerSourceSymbolChain (table : SymbolTable) : Prop :=
  ∃ records,table.records=(builtinSymbols.filter (fun p => p.1<471))++((471,"LAMBDA")::records) ∧
    CompilerSourceNameChain 478 records table.next

theorem compiler_source_chain_initial : CompilerSourceSymbolChain Full.initialSymbols := ⟨[],rfl,rfl⟩

theorem compiler_source_name_chain_snoc {start finish : Nat} {records : List (Nat × String)}
    (chain : CompilerSourceNameChain start records finish) (name : String) :
    CompilerSourceNameChain start (records++[(finish,name)]) (finish+name.toUTF8.size+1) := by
  induction records generalizing start with
  | nil =>
    change finish=start at chain
    subst finish
    exact ⟨rfl,rfl⟩
  | cons first rest ih =>
    rcases first with ⟨offset,firstName⟩
    rcases chain with ⟨same,tail⟩
    exact ⟨same,ih tail⟩

theorem compiler_source_name_chain_lower {start finish : Nat} {records : List (Nat × String)}
    (chain : CompilerSourceNameChain start records finish) : start≤finish := by
  induction records generalizing start with
  | nil => change finish=start at chain;omega
  | cons first rest ih =>
    rcases first with ⟨offset,name⟩
    have tail := ih chain.2
    omega

theorem compiler_source_name_chain_record {start finish offset : Nat} {records : List (Nat × String)} {name : String}
    (chain : CompilerSourceNameChain start records finish) (member : (offset,name)∈records) :
    start≤offset ∧ offset+name.toUTF8.size+1≤finish := by
  induction records generalizing start with
  | nil => simp at member
  | cons first rest ih =>
    rcases first with ⟨firstOffset,firstName⟩
    rcases chain with ⟨same,tail⟩
    rcases List.mem_cons.mp member with eq|later
    · cases eq
      have bound := compiler_source_name_chain_lower tail
      omega
    · have laterBound := ih tail later
      omega

def CompilerSourceChainPreserving {α : Type} (work : Front α) : Prop :=
  ∀ initial output final,CompilerSourceSymbolChain initial → work.run initial=.ok (output,final) → CompilerSourceSymbolChain final

theorem compiler_source_preserving_pure {α : Type} (value : α) :
    CompilerSourceChainPreserving (pure value) := by
  intro initial output final chain success
  change (Except.ok (value,initial) : Result (α×SymbolTable))=.ok (output,final) at success
  cases success
  exact chain

theorem compiler_source_preserving_bind {α β : Type} {first : Front α} {second : α→Front β}
    (left : CompilerSourceChainPreserving first) (right : ∀ value,CompilerSourceChainPreserving (second value)) :
    CompilerSourceChainPreserving (first >>= second) := by
  intro initial output final chain success
  change (first.run initial >>= fun (value,middle) => (second value).run middle)=.ok (output,final) at success
  cases found : first.run initial with
  | error failure => rw [found] at success;cases success
  | ok pair =>
    rcases pair with ⟨value,middle⟩
    rw [found] at success
    exact right value middle output final (left initial value middle chain found) success

theorem compiler_intern_source_preserves_chain (name : String) :
    CompilerSourceChainPreserving (Full.internSource name) := by
  intro initial output final chain success
  change ((get : Front SymbolTable).run initial >>= fun (st,middle) =>
    ((match st.records.find? (fun p => p.2==name) with
      | some (offset,_) => pure offset
      | none => do
        set {st with records:=st.records++[(st.next,name)],next:=st.next+name.toUTF8.size+1}
        pure st.next) : Front Nat).run middle)=.ok (output,final) at success
  have getEq : (get : Front SymbolTable).run initial=.ok (initial,initial) := rfl
  rw [getEq] at success
  change ((match initial.records.find? (fun p => p.2==name) with
    | some (offset,_) => pure offset
    | none => do
      set {initial with records:=initial.records++[(initial.next,name)],next:=initial.next+name.toUTF8.size+1}
      pure initial.next) : Front Nat).run initial=.ok (output,final) at success
  cases found : initial.records.find? (fun p => p.2==name) with
  | some pair =>
    rw [found] at success
    rcases pair with ⟨offset,spelling⟩
    change (Except.ok (offset,initial) : Result (Nat×SymbolTable))=.ok (output,final) at success
    cases success
    exact chain
  | none =>
    rw [found] at success
    change (Except.ok (initial.next,{initial with records:=initial.records++[(initial.next,name)],next:=initial.next+name.toUTF8.size+1}) :
      Result (Nat×SymbolTable))=.ok (output,final) at success
    have same := congrArg Prod.snd (Except.ok.inj success)
    dsimp only at same
    rw [←same]
    obtain ⟨records,recordEq,tail⟩ := chain
    refine ⟨records++[(initial.next,name)],?_,compiler_source_name_chain_snoc tail name⟩
    change initial.records++[(initial.next,name)]=_
    rw [recordEq,List.append_assoc]
    rfl

theorem compiler_source_preserving_mapM {α β : Type} (actions : α→Front β)
    (preserving : ∀ item,CompilerSourceChainPreserving (actions item)) (items : List α) :
    CompilerSourceChainPreserving (items.mapM actions) := by
  induction items with
  | nil => simpa only [List.mapM_nil] using compiler_source_preserving_pure ([] : List β)
  | cons head rest ih =>
    rw [List.mapM_cons]
    apply compiler_source_preserving_bind (preserving head)
    intro first
    apply compiler_source_preserving_bind ih
    intro tail
    exact compiler_source_preserving_pure (first::tail)

theorem compiler_datum_source_preserves_chain (fuel : Nat) (datum : Sexp) :
    CompilerSourceChainPreserving (Full.datumSource fuel datum) := by
  induction fuel generalizing datum with
  | zero =>
    intro initial output final chain success
    change (Except.error (.capacity "source nesting exceeded") : Result (Datum×SymbolTable))=.ok (output,final) at success
    cases success
  | succ fuel ih =>
    cases datum with
    | atom name =>
      change CompilerSourceChainPreserving (Full.internSource name >>= fun index => pure (Datum.atom index))
      exact compiler_source_preserving_bind (compiler_intern_source_preserves_chain name) (fun _ => compiler_source_preserving_pure _)
    | list items =>
      change CompilerSourceChainPreserving (items.mapM (Full.datumSource fuel) >>= fun values => pure (values.foldr Datum.cons (.atom 0)))
      exact compiler_source_preserving_bind (compiler_source_preserving_mapM _ ih items) (fun _ => compiler_source_preserving_pure _)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_source_chain_initial
#print axioms SlispCompiler.Correctness.compiler_source_name_chain_snoc
#print axioms SlispCompiler.Correctness.compiler_source_name_chain_lower
#print axioms SlispCompiler.Correctness.compiler_source_name_chain_record
#print axioms SlispCompiler.Correctness.compiler_source_preserving_pure
#print axioms SlispCompiler.Correctness.compiler_source_preserving_bind
#print axioms SlispCompiler.Correctness.compiler_intern_source_preserves_chain
#print axioms SlispCompiler.Correctness.compiler_source_preserving_mapM
#print axioms SlispCompiler.Correctness.compiler_datum_source_preserves_chain
