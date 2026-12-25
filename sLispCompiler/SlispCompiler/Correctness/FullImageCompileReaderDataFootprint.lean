import SlispCompiler.Correctness.FullImageReaderReturnedDataFrame
import SlispCompiler.Correctness.FullCompileLoaderCertificate
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Pure initial source conditions cover the actual compiler data writes in the returned-boundary reader API. Original source and artifacts are retained; no old module is rebuilt.
   Aided by Muse Spark and Codex. -/

private theorem physical_next_byte (segment : Word) {offset : Nat} (bound : offset+1<65536) :
    physical segment (BitVec.ofNat 16 (offset+1))=physical segment (BitVec.ofNat 16 offset)+1 := by
  unfold physical
  have low : offset%65536=offset := Nat.mod_eq_of_lt (by omega)
  have high : (offset+1)%65536=offset+1 := Nat.mod_eq_of_lt bound
  simp only [BitVec.toNat_ofNat,low,high]
  change BitVec.ofNat 20 (16*segment.toNat+(offset+1))=
    BitVec.ofNat 20 (16*segment.toNat+offset)+BitVec.ofNat 20 1
  rw [BitVec.ofNat_add_ofNat]
  congr 1

private theorem retained_word_position (segment word : Word) {base offset : Nat}
    (wordNat : word.toNat=base) (bound : base+1<65536) (position : offset=base ∨ offset=base+1) :
    physical segment (BitVec.ofNat 16 offset)=physical segment word ∨
    physical segment (BitVec.ofNat 16 offset)=physical segment word+1 := by
  have wordEq : word=BitVec.ofNat 16 base := by
    apply BitVec.eq_of_toNat_eq
    rw [wordNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rcases position with low | high
  · left;rw [low,wordEq]
  · right;rw [high,wordEq];exact physical_next_byte segment bound

private theorem retained_heap_position (segment : Word) {source : RuntimeEvalState} {next offset : Nat}
    (capacity : next<8192) (lower : 32768≤offset) (upper : offset<32768+4*next)
    (cells : ∀ address,address<next → ∃ car cdr,source.eval.data.heap address=some (car,cdr)) :
    ∃ word : Word,
      (∃ address car cdr,source.eval.data.heap address=some (car,cdr) ∧
        (word=encodeCell address ∨ word=encodeCell address+2)) ∧
      (physical segment (BitVec.ofNat 16 offset)=physical segment word ∨
        physical segment (BitVec.ofNat 16 offset)=physical segment word+1) := by
  let address := (offset-32768)/4
  have old : address<next := by dsimp [address];omega
  obtain ⟨car,cdr,cell⟩ := cells address old
  have small : address<8192 := by omega
  have encoded := encodeCell_toNat small
  by_cases first : offset<32768+4*address+2
  · refine ⟨encodeCell address,⟨address,car,cdr,cell,Or.inl rfl⟩,?_⟩
    apply retained_word_position segment _ encoded (by omega)
    dsimp [address] at *
    omega
  · have second : (encodeCell address+2).toNat=32768+4*address+2 := by
      change ((encodeCell address).toNat+2)%65536=32768+4*address+2
      rw [encoded]
      omega
    refine ⟨encodeCell address+2,⟨address,car,cdr,cell,Or.inr rfl⟩,?_⟩
    apply retained_word_position segment _ second (by omega)
    dsimp [address] at *
    omega

/-- Actual compileImage data is covered by source names, represented original
cells and the two original boundary words. The remaining source assumptions
are explicit pure initial invariants, not future machine execution facts. -/
theorem compileImage_reader_retained_data_footprint {prepared image : Image} {source : RuntimeEvalState}
    (compiled : Full.compileImage prepared=.ok image)
    (facts : PreparedSourceFacts prepared)
    (frontier : 471≤source.finish)
    (names : ∀ offset byte,(offset,byte)∈prepared.dataBytes → offset<32768 → offset<source.finish)
    (capacity : prepared.initialHeap.size<8192)
    (cells : ∀ address,address<prepared.initialHeap.size →
      ∃ car cdr,source.eval.data.heap address=some (car,cdr)) :
    FullImageReaderRetainedDataFootprint image source := by
  intro offset byte member
  rw [compileImage_dataShape compiled] at member
  simp only [List.mem_append] at member
  rcases member with (pinned | initial) | boundary
  · left
    have bound := byteWriteMap_offset_lt pinned
    simp [Binary.size] at bound
    omega
  · rcases facts.dataRange (offset,byte) initial with low | ⟨lower,upper⟩
    · exact Or.inl (names offset byte initial low)
    · obtain ⟨word,kind,position⟩ := retained_heap_position
        (BitVec.ofNat 16 image.layout.segment) capacity lower upper cells
      exact Or.inr ⟨word,Or.inl kind,position⟩
  · have bounds := boundaryDataWrites_range boundary
    have cases : offset=65532 ∨ offset=65533 ∨ offset=65534 ∨ offset=65535 := by omega
    rcases cases with first | second | third | fourth
    · exact Or.inr ⟨0xfffc,Or.inr (Or.inl rfl),
        retained_word_position _ _ (by decide : (0xfffc : Word).toNat=65532) (by decide) (Or.inl first)⟩
    · exact Or.inr ⟨0xfffc,Or.inr (Or.inl rfl),
        retained_word_position _ _ (by decide : (0xfffc : Word).toNat=65532) (by decide) (Or.inr second)⟩
    · exact Or.inr ⟨0xfffe,Or.inr (Or.inr rfl),
        retained_word_position _ _ (by decide : (0xfffe : Word).toNat=65534) (by decide) (Or.inl third)⟩
    · exact Or.inr ⟨0xfffe,Or.inr (Or.inr rfl),
        retained_word_position _ _ (by decide : (0xfffe : Word).toNat=65534) (by decide) (Or.inr fourth)⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.compileImage_reader_retained_data_footprint
