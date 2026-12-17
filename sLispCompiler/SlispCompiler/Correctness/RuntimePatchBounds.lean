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
#print axioms SlispCompiler.Correctness.patchRuntime_size
#print axioms SlispCompiler.Correctness.buildRuntime_size
#print axioms SlispCompiler.Correctness.buildRuntimeAndSymbolError_size
#print axioms SlispCompiler.Correctness.arrayByteWriteMap_offset_lt
#print axioms SlispCompiler.Correctness.byteWriteMap_consistent
