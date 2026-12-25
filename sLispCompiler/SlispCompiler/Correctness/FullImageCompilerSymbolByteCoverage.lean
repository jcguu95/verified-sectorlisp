import SlispCompiler.Correctness.FullImageCompilerNamespaceEmission
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- Exact successful compiler symbol writes cover every byte and its NUL.
   Original accumulator writes survive actual recursive insertion. This is
   source emission evidence for loader RAM, not assumed reader execution.
   Aided by Muse Spark and Codex. -/
theorem compiler_symbol_bytes_coverage (bytes : List UInt8)
    (initial : SymbolByteAcc) {output : SymbolByteAcc}
    (success : SlispCompiler.writeSymbolBytes bytes initial=.ok output) :
    (∀ write,write∈initial.1 → write∈output.1) ∧
    (∀ i (inside : i<bytes.length),(initial.2.2+i,(bytes[i]).toBitVec)∈output.1) := by
  induction bytes generalizing initial output with
  | nil =>
    simp only [SlispCompiler.writeSymbolBytes] at success
    cases success
    exact ⟨fun _ member => member,fun i inside => by simp at inside⟩
  | cons byte bytes ih =>
    rcases initial with ⟨written,offsets,index⟩
    simp only [SlispCompiler.writeSymbolBytes] at success
    by_cases present : offsets.contains index=true
    · rw [ite_eq_left present] at success
      cases success
    · rw [ite_eq_right present] at success
      have covered := ih ((index,byte.toBitVec)::written,index::offsets,index+1) success
      constructor
      · intro write member
        exact covered.1 write (List.mem_cons_of_mem _ member)
      · intro i inside
        cases i with
        | zero =>
          simpa only [Nat.add_zero,List.getElem_cons_zero] using
            covered.1 (index,byte.toBitVec) List.mem_cons_self
        | succ j =>
          have bound : j<bytes.length := by simp only [List.length_cons] at inside;omega
          simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
            covered.2 j bound

/-- Every emitted source record is nonempty, ASCII without NUL, fits the
original symbol limit, and has all name/NUL writes in the final accumulator. -/
theorem compiler_symbol_records_coverage (layout : Layout) (records : List (Nat × String))
    (initial : SymbolAcc) {output : SymbolAcc}
    (success : SlispCompiler.writeSymbolRecords layout records initial=.ok output) :
    (∀ write,write∈initial.1 → write∈output.1) ∧
    ∀ offset name,(offset,name)∈records →
      name.isEmpty=false ∧
      (∀ byte∈name.toUTF8.toList,byte≠0 ∧ byte≤127) ∧
      offset+name.toUTF8.toList.length+1≤layout.symbolLimit ∧
      (∀ i (inside : i<name.toUTF8.toList.length),
        (offset+i,(name.toUTF8.toList[i]).toBitVec)∈output.1) ∧
      (offset+name.toUTF8.toList.length,(0 : Byte))∈output.1 := by
  induction records generalizing initial output with
  | nil =>
    simp only [SlispCompiler.writeSymbolRecords] at success
    cases success
    exact ⟨fun _ member => member,fun offset name member => by simp at member⟩
  | cons record records ih =>
    rcases record with ⟨offset,name⟩
    rcases initial with ⟨written,offsets⟩
    simp only [SlispCompiler.writeSymbolRecords] at success
    by_cases invalid : (name.isEmpty || name.toUTF8.toList.any (fun b => b==0 || b>127))=true
    · rw [ite_eq_left invalid] at success
      cases success
    · rw [ite_eq_right invalid] at success
      by_cases overflow : layout.symbolLimit<offset+name.toUTF8.toList.length+1
      · rw [ite_eq_left overflow] at success
        cases success
      · rw [ite_eq_right overflow] at success
        cases inner : SlispCompiler.writeSymbolBytes (name.toUTF8.toList++[0]) (written,offsets,offset) with
        | error failure => rw [inner] at success;cases success
        | ok produced =>
          rw [inner] at success
          change SlispCompiler.writeSymbolRecords layout records (produced.1,produced.2.1)=.ok output at success
          have first := compiler_symbol_bytes_coverage _ (written,offsets,offset) inner
          have rest := ih (produced.1,produced.2.1) success
          constructor
          · intro write member
            exact rest.1 write (first.1 write member)
          · intro selected spelling member
            rcases List.mem_cons.mp member with head|later
            · cases head
              have empty : name.isEmpty=false := by
                cases e : name.isEmpty with
                | false => rfl
                | true => exact False.elim (invalid (by rw [e];rfl))
              have valid : name.toUTF8.toList.any (fun b => b==0 || b>127)=false := by
                cases e : name.toUTF8.toList.any (fun b => b==0 || b>127) with
                | false => rfl
                | true => exact False.elim (invalid (by rw [e];simp only [Bool.or_true]))
              refine ⟨empty,?_,by omega,?_,?_⟩
              · intro byte member
                have checked := List.any_eq_false.mp valid byte member
                simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,not_or] at checked
                refine ⟨checked.1,?_⟩
                change byte.toNat≤127
                have noHigh := checked.2
                change ¬127<byte.toNat at noHigh
                omega
              · intro i inside
                have bound : i<(name.toUTF8.toList++[0]).length := by simp only [List.length_append,List.length_singleton];omega
                have present := first.2 i bound
                rw [List.getElem_append_left inside] at present
                exact rest.1 _ present
              · have bound : name.toUTF8.toList.length<(name.toUTF8.toList++[0]).length := by simp
                have present := first.2 name.toUTF8.toList.length bound
                simpa [List.getElem_append_right (Nat.le_refl _)] using rest.1 _ present
            · exact rest.2 selected spelling later
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compiler_symbol_bytes_coverage
#print axioms SlispCompiler.Correctness.compiler_symbol_records_coverage
