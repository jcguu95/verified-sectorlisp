import SlispCompiler.Correctness.FullImageGetTokenPostSpaceBytes
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Reusable actual loaded native literal steps; no whole legacy code premise.
Aided by Muse Spark and Codex. -/
/-- Recognition of an architecture base opcode is an actual RuntimeCore decode. -/
theorem architecture_base_decode_runtime {bytes : List Nat} {instruction : RuntimeCore.Instruction} {length : Nat}
    (decoded : ArchitectureCore.decode bytes = some (.base instruction,length)) :
    RuntimeCore.decode bytes = some (instruction,length) := by
  cases recognized : RuntimeCore.decode bytes with
  | none =>
    simp only [ArchitectureCore.decode,recognized] at decoded
    split at decoded <;> simp at decoded
  | some pair =>
    rcases pair with ⟨actual,count⟩
    simp only [ArchitectureCore.decode,recognized,Option.some.injEq,Prod.mk.injEq,
      ArchitectureCore.Instruction.base.injEq] at decoded
    rcases decoded with ⟨rfl,rfl⟩
    rfl

theorem fullImage_literal_two_runtime_step {image : Image} {before : State} {target : Nat}
    {b0 b1 : Nat} {instruction : RuntimeCore.Instruction}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 2 = [b0,b1].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.ip = BitVec.ofNat 16 target)
    (small0 : b0 < 256) (small1 : b1 < 256)
    (decode : ∀ tail : List Nat, ArchitectureCore.decode ([b0,b1]++tail) = some (.base instruction,2)) :
    RuntimeCore.Step before (RuntimeCore.execute false instruction 2 before) := by
  have loaded : ∀ i byte, ([b0,b1].map (BitVec.ofNat 8) : List Byte)[i]? = some byte →
      before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (target+i))) = byte := by
    intro i byte selected
    have bound : i < 2 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
    have same := congrArg (fun bytes : List Byte => bytes[i]?) window
    simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
    have memory := code (target-image.layout.codeStart+i) byte same
    have address : image.layout.codeStart+(target-image.layout.codeStart+i)=target+i := by omega
    simpa only [address] using memory
  have m0 := loaded 0 (BitVec.ofNat 8 b0) (by rfl)
  have m1 := loaded 1 (BitVec.ofNat 8 b1) (by rfl)
  have fetched : (fetch before).take 2 = [b0,b1] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 2 = [0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+0) from BitVec.ofNat_add_ofNat target 0,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 1 = BitVec.ofNat 16 (target+1) from BitVec.ofNat_add_ofNat target 1]
    rw [m0,m1]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small0,Nat.mod_eq_of_lt small1]
  have decoded := decode ((fetch before).drop 2)
  rw [← fetched,List.take_append_drop] at decoded
  exact ArchitectureCore.base_step_restrict (architecture_base_decode_runtime decoded)
    ⟨.base instruction,2,decoded,.base false _ 2 before⟩

theorem fullImage_literal_three_runtime_step {image : Image} {before : State} {target : Nat}
    {b0 b1 b2 : Nat} {instruction : RuntimeCore.Instruction}
    (base : image.layout.codeStart ≤ target)
    (window : (image.code.drop (target-image.layout.codeStart)).take 3 = [b0,b1,b2].map (BitVec.ofNat 8))
    (code : CodeBytesLoaded image before)
    (cs : before.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.ip = BitVec.ofNat 16 target)
    (small0 : b0 < 256) (small1 : b1 < 256) (small2 : b2 < 256)
    (decode : ∀ tail : List Nat, ArchitectureCore.decode ([b0,b1,b2]++tail) = some (.base instruction,3)) :
    RuntimeCore.Step before (RuntimeCore.execute false instruction 3 before) := by
  have loaded : ∀ i byte, ([b0,b1,b2].map (BitVec.ofNat 8) : List Byte)[i]? = some byte →
      before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (target+i))) = byte := by
    intro i byte selected
    have bound : i < 3 := by have h := (List.getElem?_eq_some_iff.mp selected).1;simpa using h
    have same := congrArg (fun bytes : List Byte => bytes[i]?) window
    simp only [List.getElem?_take,bound,ite_eq_left,List.getElem?_drop,selected] at same
    have memory := code (target-image.layout.codeStart+i) byte same
    have address : image.layout.codeStart+(target-image.layout.codeStart+i)=target+i := by omega
    simpa only [address] using memory
  have m0 := loaded 0 (BitVec.ofNat 8 b0) (by rfl)
  have m1 := loaded 1 (BitVec.ofNat 8 b1) (by rfl)
  have m2 := loaded 2 (BitVec.ofNat 8 b2) (by rfl)
  have fetched : (fetch before).take 3 = [b0,b1,b2] := by
    unfold fetch
    rw [← List.map_take]
    rw [show (List.range 6).take 3 = [0,1,2] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [cs,entry]
    rw [show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 0 = BitVec.ofNat 16 (target+0) from BitVec.ofNat_add_ofNat target 0,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 1 = BitVec.ofNat 16 (target+1) from BitVec.ofNat_add_ofNat target 1,
      show (BitVec.ofNat 16 target : Word)+BitVec.ofNat 16 2 = BitVec.ofNat 16 (target+2) from BitVec.ofNat_add_ofNat target 2]
    rw [m0,m1,m2]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small0,Nat.mod_eq_of_lt small1,Nat.mod_eq_of_lt small2]
  have decoded := decode ((fetch before).drop 3)
  rw [← fetched,List.take_append_drop] at decoded
  exact ArchitectureCore.base_step_restrict (architecture_base_decode_runtime decoded)
    ⟨.base instruction,3,decoded,.base false _ 3 before⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_literal_two_runtime_step
#print axioms SlispCompiler.Correctness.fullImage_literal_three_runtime_step

#print axioms SlispCompiler.Correctness.architecture_base_decode_runtime
