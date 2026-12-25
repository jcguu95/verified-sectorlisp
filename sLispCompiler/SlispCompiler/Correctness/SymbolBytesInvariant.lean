import SlispCompiler.Correctness.FullCompileDataInvariant

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

abbrev SymbolAcc := List (Nat × Byte) × List Nat
abbrev SymbolByteAcc := SymbolBytesAcc

/-- Accumulator invariant actually needed by the compiler proof.  The key
    coverage clause makes the inner `contains` test usable without requiring
    an implementation-specific equality between the two lists. -/
def SymbolAccInvariant (limit : Nat) (acc : SymbolAcc) : Prop :=
  OffsetUnique acc.1 ∧
  ∀ write, write ∈ acc.1 → write.1 ∈ acc.2 ∧ write.1 < limit

theorem symbolAccInvariant_empty (limit : Nat) :
    SymbolAccInvariant limit ([],[]) := by
  constructor
  · intro first second firstMember
    simp at firstMember
  · intro write member
    simp at member

theorem symbolAccInvariant_cons {limit index : Nat} {byte : Byte}
    {written : List (Nat × Byte)} {offsets : List Nat}
    (invariant : SymbolAccInvariant limit (written,offsets))
    (fresh : index ∉ offsets) (bound : index < limit) :
    SymbolAccInvariant limit
      ((index,byte)::written,index::offsets) := by
  constructor
  · intro first second firstMember secondMember offsetEq
    simp only [List.mem_cons] at firstMember secondMember
    rcases firstMember with rfl|firstOld <;>
      rcases secondMember with rfl|secondOld
    · rfl
    · exfalso
      apply fresh
      have covered := (invariant.2 second secondOld).1
      rw [← offsetEq] at covered
      exact covered
    · exfalso
      apply fresh
      have covered := (invariant.2 first firstOld).1
      rw [offsetEq] at covered
      exact covered
    · exact invariant.1 first second firstOld secondOld offsetEq
  · intro write member
    simp only [List.mem_cons] at member
    rcases member with rfl|old
    · exact ⟨by simp,bound⟩
    · obtain ⟨covered,oldBound⟩ := invariant.2 write old
      exact ⟨by simp [covered],oldBound⟩

theorem writeSymbolLoop_invariant {limit : Nat} (bytes : List UInt8)
    (initial : SymbolByteAcc) {output : SymbolByteAcc}
    (initialInvariant : SymbolAccInvariant limit (initial.1,initial.2.1))
    (room : initial.2.2 + bytes.length ≤ limit)
    (success : SlispCompiler.writeSymbolBytes bytes initial = .ok output) :
    SymbolAccInvariant limit (output.1,output.2.1) := by
  induction bytes generalizing initial output with
  | nil =>
      simp [SlispCompiler.writeSymbolBytes] at success
      subst output
      exact initialInvariant
  | cons byte bytes ih =>
      rcases initial with ⟨written,offsets,index⟩
      change SymbolAccInvariant limit (written,offsets) at initialInvariant
      change index + (byte::bytes).length ≤ limit at room
      simp only [SlispCompiler.writeSymbolBytes] at success
      by_cases present : offsets.contains index = true
      · rw [ite_eq_left present] at success
        simp at success
      · rw [ite_eq_right present] at success
        apply ih
          (initial := ((index,byte.toBitVec)::written,index::offsets,index+1))
          (output := output)
        · apply symbolAccInvariant_cons initialInvariant
          · intro member
            exact present (List.contains_iff_mem.mpr member)
          · simp only [List.length_cons] at room
            omega
        · change index+1+bytes.length ≤ limit
          simp only [List.length_cons] at room
          omega
        · exact success

theorem symbolRecordsLoop_invariant (layout : Layout)
    (records : List (Nat × String)) (initial : SymbolAcc) {output : SymbolAcc}
    (initialInvariant : SymbolAccInvariant layout.symbolLimit initial)
    (success : SlispCompiler.writeSymbolRecords layout records initial = .ok output) :
    SymbolAccInvariant layout.symbolLimit output := by
  induction records generalizing initial output with
  | nil =>
      simp [SlispCompiler.writeSymbolRecords] at success
      subst output
      exact initialInvariant
  | cons record records ih =>
      rcases record with ⟨offset,name⟩
      rcases initial with ⟨written,offsets⟩
      simp only [SlispCompiler.writeSymbolRecords] at success
      by_cases invalid :
          (name.isEmpty || name.toUTF8.toList.any
            (fun byte => byte == 0 || byte > 127)) = true
      · rw [ite_eq_left invalid] at success
        simp at success
      · rw [ite_eq_right invalid] at success
        by_cases overflow : layout.symbolLimit <
            offset+name.toUTF8.toList.length+1
        · rw [ite_eq_left overflow] at success
          simp at success
        · rw [ite_eq_right overflow] at success
          cases innerEq : SlispCompiler.writeSymbolBytes (name.toUTF8.toList ++ [0])
              (written,offsets,offset) with
          | error failure =>
              rw [innerEq] at success
              change Except.error failure = Except.ok output at success
              cases success
          | ok inner =>
              rcases inner with ⟨nextWritten,nextOffsets,nextIndex⟩
              rw [innerEq] at success
              change SlispCompiler.writeSymbolRecords layout records
                (nextWritten,nextOffsets) = .ok output at success
              apply ih
                (initial := (nextWritten,nextOffsets)) (output := output)
              · apply writeSymbolLoop_invariant
                  (bytes := name.toUTF8.toList ++ [0])
                  (initial := (written,offsets,offset))
                  (output := (nextWritten,nextOffsets,nextIndex))
                  initialInvariant
                · simp only [List.length_append,List.length_singleton]
                  omega
                · exact innerEq
              · exact success

/-- The executable compiler now exposes the recursive normal form directly. -/
theorem symbolBytes_normalForm (program : Program) (layout : Layout) :
    symbolBytes program layout =
      (fun acc : SymbolAcc => acc.1.reverse) <$>
        SlispCompiler.writeSymbolRecords layout program.symbols ([],[]) := by
  rfl

/-- Final postcondition from the recursive symbol-emission invariant. -/
theorem symbolBytes_post_of_normalForm {program : Program} {layout : Layout}
    {writes : List (Nat × Byte)}
    (normalForm : symbolBytes program layout =
      (fun acc : SymbolAcc => acc.1.reverse) <$>
        SlispCompiler.writeSymbolRecords layout program.symbols ([],[]))
    (success : symbolBytes program layout = .ok writes) :
    OffsetUnique writes ∧
      ∀ write, write ∈ writes → write.1 < layout.symbolLimit := by
  rw [normalForm] at success
  cases loopEq : SlispCompiler.writeSymbolRecords layout program.symbols ([],[]) with
  | error failure =>
      rw [loopEq] at success
      cases success
  | ok output =>
      rw [loopEq] at success
      have outputEq : output.1.reverse = writes := by
        exact Except.ok.inj success
      subst writes
      have invariant := symbolRecordsLoop_invariant layout program.symbols
        ([],[]) (symbolAccInvariant_empty layout.symbolLimit) loopEq
      constructor
      · exact invariant.1.reverse
      · intro write member
        rw [List.mem_reverse] at member
        exact (invariant.2 write member).2

theorem symbolBytes_post {program : Program} {layout : Layout}
    {writes : List (Nat × Byte)}
    (success : symbolBytes program layout = .ok writes) :
    OffsetUnique writes ∧
      ∀ write, write ∈ writes → write.1 < layout.symbolLimit :=
  symbolBytes_post_of_normalForm (symbolBytes_normalForm program layout) success

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.symbolAccInvariant_cons
#print axioms SlispCompiler.Correctness.writeSymbolLoop_invariant
#print axioms SlispCompiler.Correctness.symbolRecordsLoop_invariant
#print axioms SlispCompiler.Correctness.symbolBytes_normalForm
#print axioms SlispCompiler.Correctness.symbolBytes_post_of_normalForm
#print axioms SlispCompiler.Correctness.symbolBytes_post
