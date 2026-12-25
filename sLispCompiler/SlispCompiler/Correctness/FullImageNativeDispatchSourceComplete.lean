import SlispCompiler.Correctness.FullImageNativeDispatchSearch

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Every bounded source member is found by the exact word search of any
successful compiler tree. Induction is on compiler fuel, without a depth cap. -/
theorem fullImage_native_word_search_source_complete {fuel cell : Nat} {nodes : List Nat} {code : List Asm}
    (tree : Full.dispatchTree fuel nodes=.ok code) (sorted : nodes.Pairwise (· < ·))
    (bound : ∀ node,node∈nodes → node<8192) (member : cell∈nodes) :
    fullImageNativeWordSearch fuel nodes (BitVec.ofNat 16 (32768+4*cell))=some cell := by
  induction fuel generalizing nodes code with
  | zero => simp [Full.dispatchTree] at tree
  | succ fuel ih =>
    have positive : 0<nodes.length := List.length_pos_of_mem member
    obtain ⟨pivot,left,right,leftCode,rightCode,labelEq,leftEq,split,leftTree,rightTree,codeEq⟩ := dispatchTree_head positive tree
    have nodesEq : nodes=left++pivot::right := by
      calc
        nodes=nodes.take (nodes.length/2)++nodes.drop (nodes.length/2) := (List.take_append_drop _ _).symm
        _=left++pivot::right := by rw [←leftEq,split]
    have cellBound := bound cell member
    have pivotBound := bound pivot (List.mem_of_mem_drop (by rw [split];simp))
    have equal : BitVec.ofNat 16 (32768+4*cell)=BitVec.ofNat 16 (32768+4*pivot) ↔ cell=pivot := by
      constructor
      · intro same;have n := congrArg BitVec.toNat same;simp only [BitVec.toNat_ofNat] at n;omega
      · intro same;rw [same]
    have less : (BitVec.ofNat 16 (32768+4*cell)).toNat<(BitVec.ofNat 16 (32768+4*pivot)).toNat ↔ cell<pivot := by
      simp only [BitVec.toNat_ofNat];omega
    rcases dispatchChildSelection_of_pairwise sorted pivot left right leftEq split member with same | below | above
    · have wordEq := equal.mpr same
      simp only [fullImageNativeWordSearch,split,wordEq,ite_true]
      rw [same]
    · have unequal : ¬BitVec.ofNat 16 (32768+4*cell)=BitVec.ofNat 16 (32768+4*pivot) := by intro h;have := equal.mp h;omega
      have wordLess := less.mpr below.1
      have childSorted : left.Pairwise (· < ·) := by rw [nodesEq] at sorted;exact (List.pairwise_append.mp sorted).1
      have childBound : ∀ node,node∈left → node<8192 := by intro node h;exact bound node (by rw [nodesEq];simp [h])
      simp only [fullImageNativeWordSearch,split,unequal,ite_false,wordLess,ite_true]
      rw [←leftEq]
      exact ih leftTree childSorted childBound below.2
    · have unequal : ¬BitVec.ofNat 16 (32768+4*cell)=BitVec.ofNat 16 (32768+4*pivot) := by intro h;have := equal.mp h;omega
      have notLess : ¬(BitVec.ofNat 16 (32768+4*cell)).toNat<(BitVec.ofNat 16 (32768+4*pivot)).toNat := by intro h;have := less.mp h;omega
      have childSorted : right.Pairwise (· < ·) := by rw [nodesEq] at sorted;exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).2
      have childBound : ∀ node,node∈right → node<8192 := by intro node h;exact bound node (by rw [nodesEq];simp [h])
      simp only [fullImageNativeWordSearch,split,unequal,ite_false,notLess]
      exact ih rightTree childSorted childBound above.2

/-- The full compiler's static source cell is selected, under explicit
unwrapped pointer capacity; atoms/dynamic pointers retain the generic result. -/
theorem fullCompile_native_word_search_source_complete {text : String} {image : Image} {cell : Nat}
    (compiled : Full.compile text=.ok image) (capacity : image.initialHeap.size≤8192)
    (member : cell<image.initialHeap.size) :
    fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size)
      (BitVec.ofNat 16 (32768+4*cell))=some cell := by
  obtain ⟨items,code,before,after,external,tree,occurs,assembled⟩ := fullCompile_dispatchTreeAssembly compiled
  exact fullImage_native_word_search_source_complete tree List.pairwise_lt_range
    (by intro node h;have := List.mem_range.mp h;omega) (List.mem_range.mpr member)

end SlispCompiler.Correctness
