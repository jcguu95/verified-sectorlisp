import SectorLisp.X86.SymbolScanRep
import SectorLisp.X86.InternCopyTable

namespace SectorLisp.X86

/-- The semantic ordered name-table result is computed solely from input
names and the old frontier, independently of any proposed CPU output. -/
structure InternNameResult where
  symbol : Nat
  records : List (Nat × List Byte)
  finish : Nat

def internName (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) : InternNameResult :=
  match firstInitialName token records with
  | some symbol => ⟨symbol,records,finish⟩
  | none => ⟨finish,records++[(finish,token)],finish+token.length+1⟩

theorem intern_name_existing {token : List Byte} {records : List (Nat × List Byte)} {finish symbol : Nat}
    (found : firstInitialName token records = some symbol) :
    internName token records finish = ⟨symbol,records,finish⟩ := by simp only [internName,found]

theorem intern_name_new {token : List Byte} {records : List (Nat × List Byte)} {finish : Nat}
    (missing : firstInitialName token records = none) :
    internName token records finish = ⟨finish,records++[(finish,token)],finish+token.length+1⟩ := by
  simp only [internName,missing]

/-- The semantic result always points to the first matching spelling in
its output table, retaining first-match order even with duplicate old names. -/
theorem intern_name_first_match (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) :
    firstInitialName token (internName token records finish).records = some (internName token records finish).symbol := by
  cases lookup : firstInitialName token records with
  | none =>
    rw [intern_name_new lookup]
    exact first_initial_name_append_new lookup
  | some symbol =>
    rw [intern_name_existing lookup]
    exact lookup

/-- Intern preserves the old table order and either retains its frontier
or appends exactly one NUL-terminated record. No machine state is an argument. -/
theorem intern_name_table_cases (token : List Byte) (records : List (Nat × List Byte)) (finish : Nat) :
    ((internName token records finish).records=records ∧ (internName token records finish).finish=finish) ∨
    ((internName token records finish).records=records++[(finish,token)] ∧
      (internName token records finish).finish=finish+token.length+1 ∧
      (internName token records finish).symbol=finish) := by
  cases lookup : firstInitialName token records with
  | none => rw [intern_name_new lookup]; exact Or.inr ⟨rfl,rfl,rfl⟩
  | some symbol => rw [intern_name_existing lookup]; exact Or.inl ⟨rfl,rfl⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_name_existing
#print axioms SectorLisp.X86.intern_name_new
#print axioms SectorLisp.X86.intern_name_first_match
#print axioms SectorLisp.X86.intern_name_table_cases
