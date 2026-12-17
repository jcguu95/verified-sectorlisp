import SlispCompiler.Correctness.Contract

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-! Bounds preserved by the full compiler's runtime patch arrays. -/

theorem foldSetIfInBounds_size (writes : List (Nat × Nat))
    (base : Nat) (bytes : Array Nat) :
    (writes.foldl (fun bytes write =>
      bytes.setIfInBounds (base+write.2) write.1) bytes).size = bytes.size := by
  induction writes generalizing bytes with
  | nil => rfl
  | cons write writes ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp

theorem binaryRuntime_size : (Binary.bytes.take 471).toArray.size = 471 := by
  simp [Binary.size]

theorem patchRuntimeBytes_size (runtime : Array Nat) (base : Nat)
    (bytes : List Nat) :
    (Full.patchRuntimeBytes runtime base bytes).size = runtime.size := by
  exact foldSetIfInBounds_size bytes.zipIdx base runtime

theorem foldSetIfInBounds_getElem?_frame {writes : List (Nat × Nat)}
    {base index : Nat} {runtime : Array Nat}
    (separate : ∀ write, write ∈ writes → base+write.2 ≠ index) :
    (writes.foldl (fun runtime write =>
      runtime.setIfInBounds (base+write.2) write.1) runtime)[index]? =
      runtime[index]? := by
  induction writes generalizing runtime with
  | nil => rfl
  | cons write writes ih =>
    simp only [List.foldl_cons]
    rw [ih]
    · exact Array.getElem?_setIfInBounds_ne
        (separate write (by simp only [List.mem_cons, true_or]))
    · intro tail tailMember
      exact separate tail (by simp only [List.mem_cons, tailMember, or_true])

theorem foldSetIfInBounds_getElem?_of_mem {writes : List (Nat × Nat)}
    {base value index : Nat} {runtime : Array Nat}
    (indicesUnique : (writes.map Prod.snd).Nodup)
    (member : (value,index) ∈ writes)
    (bound : base+index < runtime.size) :
    (writes.foldl (fun runtime write =>
      runtime.setIfInBounds (base+write.2) write.1) runtime)[base+index]? =
      some value := by
  induction writes generalizing runtime with
  | nil => simp at member
  | cons write writes ih =>
    rcases write with ⟨headValue,headIndex⟩
    simp only [List.map_cons,List.nodup_cons] at indicesUnique
    simp only [List.mem_cons,Prod.mk.injEq] at member
    simp only [List.foldl_cons]
    rcases member with head|tail
    · rcases head with ⟨rfl,rfl⟩
      rw [foldSetIfInBounds_getElem?_frame]
      · exact Array.getElem?_setIfInBounds_self_of_lt bound
      · intro write writeMember equal
        apply indicesUnique.1
        have indexMember : write.2 ∈ writes.map Prod.snd :=
          List.mem_map_of_mem writeMember
        have indexEq : write.2 = index := Nat.add_left_cancel equal
        simpa [indexEq] using indexMember
    · apply ih indicesUnique.2 tail
      simpa using bound

/-- Every in-range source byte is written at its indexed destination. -/
theorem patchRuntimeBytes_getElem? {runtime : Array Nat} {base : Nat}
    {bytes : List Nat} {index : Nat} (indexBound : index < bytes.length)
    (writeBound : base+index < runtime.size) :
    (Full.patchRuntimeBytes runtime base bytes)[base+index]? = bytes[index]? := by
  have selected := List.getElem?_eq_getElem indexBound
  have member : (bytes[index],index) ∈ bytes.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.2 selected
  have unique : (bytes.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  unfold Full.patchRuntimeBytes
  rw [foldSetIfInBounds_getElem?_of_mem unique member writeBound]
  exact selected.symm

/-- A patch leaves every offset outside its contiguous write interval intact. -/
theorem patchRuntimeBytes_getElem?_frame {runtime : Array Nat} {base : Nat}
    {bytes : List Nat} {index : Nat}
    (outside : index < base ∨ base+bytes.length ≤ index) :
    (Full.patchRuntimeBytes runtime base bytes)[index]? = runtime[index]? := by
  unfold Full.patchRuntimeBytes
  apply foldSetIfInBounds_getElem?_frame
  intro write writeMember
  have writeBound := List.snd_lt_of_mem_zipIdx writeMember
  omega

/-- A successful tail of non-overlapping patches preserves the selected
    offset.  Patch payloads have length `3 + (length-3)`. -/
theorem patchRuntime_getElem?_frame {labels : List (Nat × Nat)}
    {patches : List (Nat × Nat × Nat)} {runtime output : Array Nat}
    {index : Nat}
    (patched : Full.patchRuntime labels patches runtime = .ok output)
    (separate : ∀ offset length label,
      (offset,length,label) ∈ patches →
      index < offset ∨ offset+(3+(length-3)) ≤ index) :
    output[index]? = runtime[index]? := by
  induction patches generalizing runtime with
  | nil =>
    simp [Full.patchRuntime] at patched
    subst output
    rfl
  | cons patch rest ih =>
    rcases patch with ⟨offset,length,label⟩
    cases found : lookupLabel labels label with
    | error failure =>
      rw [Full.patchRuntime,found] at patched
      cases patched
    | ok target =>
      rw [Full.patchRuntime,found] at patched
      let bytes := [0xe9] ++ relativeBytes target (offset+3) ++
        List.replicate (length-3) 0x90
      have tail := ih patched (fun tailOffset tailLength tailLabel member =>
        separate tailOffset tailLength tailLabel
          (by simp only [List.mem_cons,member,or_true]))
      rw [tail]
      apply patchRuntimeBytes_getElem?_frame
      have head := separate offset length label
        (by simp only [List.mem_cons,true_or])
      have bytesLength : bytes.length = 3+(length-3) := by
        simp [bytes,relativeBytes,wordBytes]
        omega
      rw [bytesLength]
      exact head

theorem patchRuntime_size {labels : List (Nat × Nat)}
    {patches : List (Nat × Nat × Nat)} {runtime output : Array Nat}
    (patched : Full.patchRuntime labels patches runtime = .ok output) :
    output.size = runtime.size := by
  induction patches generalizing runtime with
  | nil =>
    simp [Full.patchRuntime] at patched
    subst output
    rfl
  | cons patch rest ih =>
    rcases patch with ⟨offset,length,label⟩
    cases found : lookupLabel labels label with
    | error failure =>
      rw [Full.patchRuntime, found] at patched
      cases patched
    | ok target =>
      rw [Full.patchRuntime, found] at patched
      have tail := ih patched
      exact tail.trans (patchRuntimeBytes_size runtime offset _)

theorem buildRuntime_size {labels : List (Nat × Nat)} {runtime : Array Nat}
    (built : Full.buildRuntime labels = .ok runtime) : runtime.size = 471 := by
  exact (patchRuntime_size built).trans binaryRuntime_size

/-- The first runtime patch replaces Eval's six-byte entry block by a near
    jump to native label 4 followed by three NOP bytes. -/
theorem buildRuntime_evalPatch_getElem? {labels : List (Nat × Nat)}
    {runtime : Array Nat} {target index : Nat}
    (label4 : lookupLabel labels 4 = .ok target)
    (built : Full.buildRuntime labels = .ok runtime)
    (indexBound : index < 6) :
    runtime[409+index]? =
      ([0xe9] ++ relativeBytes target 412 ++
        List.replicate 3 0x90)[index]? := by
  let bytes := [0xe9] ++ relativeBytes target 412 ++
    List.replicate 3 0x90
  have bytesLength : bytes.length = 6 := by
    simp [bytes,relativeBytes,wordBytes]
  let initial := (Binary.bytes.take 471).toArray
  have initialSize : initial.size = 471 := by
    exact binaryRuntime_size
  have firstPoint :
      (Full.patchRuntimeBytes initial 409 bytes)[409+index]? = bytes[index]? := by
    apply patchRuntimeBytes_getElem?
    · omega
    · omega
  unfold Full.buildRuntime at built
  rw [Full.patchRuntime,label4] at built
  change Full.patchRuntime labels
    [(240,6,6),(304,4,7),(288,3,8),(86,4,9),(170,4,10),(189,3,12)]
    (Full.patchRuntimeBytes initial 409 bytes) = .ok runtime at built
  have tailFrame : runtime[409+index]? =
      (Full.patchRuntimeBytes initial 409 bytes)[409+index]? := by
    apply patchRuntime_getElem?_frame built
    intro offset length label member
    simp only [List.mem_cons] at member
    rcases member with h|h|h|h|h|h
    all_goals simp_all
    all_goals omega
  exact tailFrame.trans (firstPoint.trans (by rfl))

theorem buildRuntimeAndSymbolError_size {labels : List (Nat × Nat)}
    {output : Array Nat × Nat}
    (built : Full.buildRuntimeAndSymbolError labels = .ok output) :
    output.1.size = 471 := by
  unfold Full.buildRuntimeAndSymbolError at built
  cases runtimeResult : Full.buildRuntime labels with
  | error failure => rw [runtimeResult] at built; cases built
  | ok runtime =>
    rw [runtimeResult] at built
    cases symbolResult : lookupLabel labels 11 with
    | error failure => rw [symbolResult] at built; cases built
    | ok symbolError =>
      rw [symbolResult] at built
      injection built with outputEq
      subst output
      exact buildRuntime_size runtimeResult

theorem buildRuntimeAndSymbolError_runtime {labels : List (Nat × Nat)}
    {output : Array Nat × Nat}
    (built : Full.buildRuntimeAndSymbolError labels = .ok output) :
    Full.buildRuntime labels = .ok output.1 := by
  unfold Full.buildRuntimeAndSymbolError at built
  cases runtimeResult : Full.buildRuntime labels with
  | error failure => rw [runtimeResult] at built; cases built
  | ok runtime =>
    rw [runtimeResult] at built
    cases symbolResult : lookupLabel labels 11 with
    | error failure => rw [symbolResult] at built; cases built
    | ok symbolError =>
      rw [symbolResult] at built
      injection built with outputEq
      subst output
      simpa using runtimeResult

theorem byteWriteMap_offset_lt {values : List Nat} {offset : Nat} {byte : Byte}
    (member : (offset,byte) ∈
      values.zipIdx.map (fun (value,index) => (index,BitVec.ofNat 8 value))) :
    offset < values.length := by
  rcases List.mem_map.1 member with ⟨pair,pairMember,pairEq⟩
  rcases pair with ⟨value,index⟩
  simp only at pairEq
  injection pairEq with offsetEq byteEq
  subst offset
  exact List.snd_lt_of_mem_zipIdx pairMember

theorem zipIdx_value_unique {values : List α} {index : Nat} {first second : α}
    (firstMember : (first,index) ∈ values.zipIdx)
    (secondMember : (second,index) ∈ values.zipIdx) : first = second := by
  rw [List.mk_mem_zipIdx_iff_getElem?] at firstMember secondMember
  rw [firstMember] at secondMember
  exact Option.some.inj secondMember

theorem byteWriteMap_consistent {values : List Nat} {offset : Nat}
    {first second : Byte}
    (firstMember : (offset,first) ∈
      values.zipIdx.map (fun (value,index) => (index,BitVec.ofNat 8 value)))
    (secondMember : (offset,second) ∈
      values.zipIdx.map (fun (value,index) => (index,BitVec.ofNat 8 value))) :
    first = second := by
  rcases List.mem_map.1 firstMember with ⟨firstPair,firstZipped,firstEq⟩
  rcases List.mem_map.1 secondMember with ⟨secondPair,secondZipped,secondEq⟩
  rcases firstPair with ⟨firstValue,firstIndex⟩
  rcases secondPair with ⟨secondValue,secondIndex⟩
  simp only at firstEq secondEq
  injection firstEq with firstOffset firstByte
  injection secondEq with secondOffset secondByte
  subst firstIndex
  subst secondIndex
  have valueEq := zipIdx_value_unique firstZipped secondZipped
  subst secondValue
  exact firstByte.symm.trans secondByte

theorem arrayByteWriteMap_offset_lt {values : Array Nat} {offset : Nat} {byte : Byte}
    (member : (offset,byte) ∈
      values.toList.zipIdx.map (fun (value,index) => (index,BitVec.ofNat 8 value))) :
    offset < values.size := by
  simpa using byteWriteMap_offset_lt member

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.foldSetIfInBounds_size
#print axioms SlispCompiler.Correctness.binaryRuntime_size
#print axioms SlispCompiler.Correctness.patchRuntimeBytes_size
#print axioms SlispCompiler.Correctness.patchRuntimeBytes_getElem?
#print axioms SlispCompiler.Correctness.patchRuntimeBytes_getElem?_frame
#print axioms SlispCompiler.Correctness.patchRuntime_getElem?_frame
#print axioms SlispCompiler.Correctness.patchRuntime_size
#print axioms SlispCompiler.Correctness.buildRuntime_size
#print axioms SlispCompiler.Correctness.buildRuntime_evalPatch_getElem?
#print axioms SlispCompiler.Correctness.buildRuntimeAndSymbolError_size
#print axioms SlispCompiler.Correctness.arrayByteWriteMap_offset_lt
#print axioms SlispCompiler.Correctness.byteWriteMap_consistent
