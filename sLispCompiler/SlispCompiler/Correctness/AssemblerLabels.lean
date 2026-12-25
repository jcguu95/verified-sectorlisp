import SlispCompiler.Correctness.Contract

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-! Successful assembly cannot synthesize relocation labels: its result table
    is exactly the checked local table followed by the declared externals. -/

theorem assemblerLabelsCorrect : AssemblerLabelsCorrect := by
  intro layout items external labels bytes assembled
  unfold assemble at assembled
  cases positioned : labelPositions layout.codeStart items with
  | error failure =>
      rw [positioned] at assembled
      change Except.error failure = Except.ok (bytes,labels) at assembled
      contradiction
  | ok own =>
      rw [positioned] at assembled
      dsimp at assembled
      by_cases collision : own.any (fun p => external.any (fun q => p.1 == q.1))
      · rw [if_pos collision] at assembled
        change Except.error (CompileError.invalid "external assembly label collision") =
          Except.ok (bytes,labels) at assembled
        contradiction
      · rw [if_neg collision] at assembled
        cases emitted : assembleBytes layout items (own ++ external) with
        | error failure =>
            rw [emitted] at assembled
            change Except.error failure = Except.ok (bytes,labels) at assembled
            contradiction
        | ok result =>
            rcases result with ⟨offset,output⟩
            rw [emitted] at assembled
            dsimp at assembled
            by_cases overflow : offset > layout.codeLimit
            · rw [if_pos overflow] at assembled
              change Except.error (CompileError.capacity "code overlaps the stack region") =
                Except.ok (bytes,labels) at assembled
              contradiction
            · rw [if_neg overflow] at assembled
              have labelEquality : own ++ external = labels :=
                congrArg Prod.snd (Except.ok.inj assembled)
              exact ⟨own,rfl,labelEquality.symm⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.assemblerLabelsCorrect
