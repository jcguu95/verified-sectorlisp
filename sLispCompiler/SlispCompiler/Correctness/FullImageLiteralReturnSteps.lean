import SlispCompiler.Correctness.FullImageGetTokenFinishBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual native1/4-byte RuntimeCore instructions. Aided by Muse Spark and Codex. -/
theorem fullImage_literal_one_runtime_step {image : Image} {before : State} {target : Nat}
    {b0 : Nat} {instruction : RuntimeCore.Instruction}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 1 = [b0].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.ip = BitVec.ofNat 16 target)
    (small0 : b0 < 256)
    (decode : ∀ tail : List Nat, ArchitectureCore.decode ([b0]++tail) = some (.base instruction,1)) :
    RuntimeCore.Step before (RuntimeCore.execute false instruction 1 before) := by
  have loaded : ∀ i byte, ([b0].map (BitVec.ofNat 8) : List Byte)[i]? = some byte →
      before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (target+i))) = byte := by
    intro i byte selected
    have bound : i < 1 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
    have same := congrArg (fun bytes : List Byte => bytes[i]?) window
    simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
    have memory := code (target-image.layout.codeStart+i) byte same
    have address : image.layout.codeStart+(target-image.layout.codeStart+i)=target+i := by omega
    simpa only [address] using memory
  have m0 := loaded 0 (BitVec.ofNat 8 b0) (by rfl)
  have fetched : (fetch before).take 1 = [b0] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 1 = [0] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+0) from BitVec.ofNat_add_ofNat target 0]
    rw [m0]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small0]
  have decoded := decode ((fetch before).drop 1)
  rw [← fetched,List.take_append_drop] at decoded
  exact ArchitectureCore.base_step_restrict (architecture_base_decode_runtime decoded)
    ⟨.base instruction,1,decoded,.base false _ 1 before⟩

theorem fullImage_literal_four_runtime_step {image : Image} {before : State} {target : Nat}
    {b0 b1 b2 b3 : Nat} {instruction : RuntimeCore.Instruction}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 4 = [b0,b1,b2,b3].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.ip = BitVec.ofNat 16 target)
    (small0 : b0 < 256) (small1 : b1 < 256) (small2 : b2 < 256) (small3 : b3 < 256)
    (decode : ∀ tail : List Nat, ArchitectureCore.decode ([b0,b1,b2,b3]++tail) = some (.base instruction,4)) :
    RuntimeCore.Step before (RuntimeCore.execute false instruction 4 before) := by
  have loaded : ∀ i byte, ([b0,b1,b2,b3].map (BitVec.ofNat 8) : List Byte)[i]? = some byte →
      before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (target+i))) = byte := by
    intro i byte selected
    have bound : i < 4 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
    have same := congrArg (fun bytes : List Byte => bytes[i]?) window
    simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
    have memory := code (target-image.layout.codeStart+i) byte same
    have address : image.layout.codeStart+(target-image.layout.codeStart+i)=target+i := by omega
    simpa only [address] using memory
  have m0 := loaded 0 (BitVec.ofNat 8 b0) (by rfl)
  have m1 := loaded 1 (BitVec.ofNat 8 b1) (by rfl)
  have m2 := loaded 2 (BitVec.ofNat 8 b2) (by rfl)
  have m3 := loaded 3 (BitVec.ofNat 8 b3) (by rfl)
  have fetched : (fetch before).take 4 = [b0,b1,b2,b3] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 4 = [0,1,2,3] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+0) from BitVec.ofNat_add_ofNat target 0,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 1 = BitVec.ofNat 16 (target+1) from BitVec.ofNat_add_ofNat target 1,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 2 = BitVec.ofNat 16 (target+2) from BitVec.ofNat_add_ofNat target 2,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 3 = BitVec.ofNat 16 (target+3) from BitVec.ofNat_add_ofNat target 3]
    rw [m0,m1,m2,m3]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small0,Nat.mod_eq_of_lt small1,Nat.mod_eq_of_lt small2,Nat.mod_eq_of_lt small3]
  have decoded := decode ((fetch before).drop 4)
  rw [← fetched,List.take_append_drop] at decoded
  exact ArchitectureCore.base_step_restrict (architecture_base_decode_runtime decoded)
    ⟨.base instruction,4,decoded,.base false _ 4 before⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_literal_one_runtime_step
#print axioms SlispCompiler.Correctness.fullImage_literal_four_runtime_step
