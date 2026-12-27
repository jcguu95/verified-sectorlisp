import SectorLispWasm.FieldFailureCalls

namespace SectorLisp.WasmBridge
open Wasm IrisWasm SlispCompiler SlispCompiler.Wasm

/-- Every raw aligned non-atom word has its exact source cell encoding.
No cell liveness or global heap-window bound is required. -/
theorem aligned_raw_cell (p : I32) (notAtom : 32768≤p.toNat)
    (aligned : p &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0) :
    ∃ index : Nat, p=runtimeWord (.cell index) ∧ 32768+4*index<4294967296 ∧ (copyIndex p).toNat=index := by
  let index := (p.toNat-32768)/4
  have mask := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and] at mask
  change p.toNat &&& 3=0 at mask
  have rem : p.toNat%4=0 := by
    rw [←Nat.and_two_pow_sub_one_eq_mod p.toNat 2]
    exact mask
  have packed := Nat.mod_add_div (p.toNat-32768) 4
  have wordNat : 32768+4*index=p.toNat := by dsimp only [index];omega
  have bound : 32768+4*index<4294967296 := by rw [wordNat];exact p.isLt
  have word : p=runtimeWord (.cell index) := by
    apply BitVec.eq_of_toNat_eq
    rw [runtimeWord_toNat (show Encodable (.cell index) from bound)]
    exact wordNat.symm
  exact ⟨index,word,bound,by rw [word];exact copy_index_source index bound⟩

/-- The actual raw-word/count comparison supplies a complete count trigger.
Both words may range over the whole unsigned i32 domain. -/
theorem raw_count_failure_trigger (env : FieldFailureRuntime) (s : StoreRecord) (m : Memory)
    (p count : I32) (g : Global) (notAtom : 32768≤p.toNat)
    (aligned : p &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0)
    (lookup : s.globals[env.countAddress]?=some g) (value : g.val=.int32 count)
    (full : count.toNat≤(copyIndex p).toNat) :
    FieldFailureTrigger env s m p 4 (copyIndex p) := by
  obtain ⟨index,word,bound,indexValue⟩ := aligned_raw_cell p notAtom aligned
  have countWord : BitVec.ofNat 32 count.toNat=count := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt count.isLt]
  have indexWord : BitVec.ofNat 32 index=copyIndex p := by
    apply BitVec.eq_of_toNat_eq
    rw [indexValue]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : index<4294967296)]
  rw [←indexWord]
  exact .count index count.toNat g word lookup (by rw [countWord];exact value)
    bound count.isLt (by rw [indexValue] at full;exact full)

/-- Any invalid pair of actual atomic halfwords produces the first rejecting
field in execution order, including a bad second field after a valid first. -/
theorem atomic_invalid_failure_trigger (env : FieldFailureRuntime) (s : StoreRecord) (m : Memory)
    (p : I32) (room : p.toNat+3<32768) (memory : s.mems[0]?=some m)
    (capacity : p.toNat+4≤lengthMem m)
    (invalid : ¬(((halfAt m p.toNat).toNat<32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0) ∧
      ((halfAt m (p.toNat+2)).toNat<32768 ∨ halfAt m (p.toNat+2) &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0))) :
    ∃ detail : I32, FieldFailureTrigger env s m p 6 detail := by
  by_cases head : (halfAt m p.toNat).toNat<32768 ∨ halfAt m p.toNat &&& BitVec.ofNat 32 3=BitVec.ofNat 32 0
  · refine ⟨halfAt m (p.toNat+2),.second room memory capacity head ?_ ?_⟩
    · have noAtom : ¬(halfAt m (p.toNat+2)).toNat<32768 := fun h => invalid ⟨head,.inl h⟩
      omega
    · exact fun h => invalid ⟨head,.inr h⟩
  · refine ⟨halfAt m p.toNat,.first room memory (by omega) ?_ ?_⟩
    · have noAtom : ¬(halfAt m p.toNat).toNat<32768 := fun h => head (.inl h)
      omega
    · exact fun h => head (.inr h)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.aligned_raw_cell
#print axioms SectorLisp.WasmBridge.raw_count_failure_trigger
#print axioms SectorLisp.WasmBridge.atomic_invalid_failure_trigger
