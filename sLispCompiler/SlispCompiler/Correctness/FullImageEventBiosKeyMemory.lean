import SlispCompiler.Correctness.FullImageEventBiosLoaderCode
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 262144
/- Initial key RAM is derived from source input, never from successful I/O.
   Aided by Muse Spark and Codex. -/
theorem fullImageEventBiosMemory_key_word (base : Memory) (world : BiosWorld)
    {index : Nat} {key : BiosKey} (found : world.keys[index]?=some key)
    (upper : 197120+2*index+1<262142) :
    read16 (fullImageEventBiosMemory base world) (BitVec.ofNat 20 (197120+2*index))=key.word := by
  have first : (BitVec.ofNat 20 (197120+2*index)).toNat=197120+2*index := by
    simp only [BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by omega)
  have next : (BitVec.ofNat 20 (197120+2*index)+1).toNat=197120+2*index+1 := by
    simp only [BitVec.toNat_add,first,show (1 : Address).toNat=1 by decide]
    exact Nat.mod_eq_of_lt (by omega)
  have lowIndex : (197120+2*index-197120)/2=index := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left index (by decide)
  have highIndex : (197120+2*index+1-197120)/2=index := by
    rw [Nat.add_assoc,Nat.add_sub_cancel_left]
    omega
  have lowParity : (197120+2*index-197120)%2=0 := by
    rw [Nat.add_sub_cancel_left,Nat.mul_mod_right]
  have highParity : (197120+2*index+1-197120)%2≠0 := by
    rw [Nat.add_assoc,Nat.add_sub_cancel_left]
    omega
  have low : fullImageEventBiosMemory base world (BitVec.ofNat 20 (197120+2*index))=BitVec.ofNat 8 key.word.toNat := by
    simp only [fullImageEventBiosMemory,first]
    rw [ite_eq_right (show ¬ (88≤197120+2*index ∧ 197120+2*index<92) by omega),
      ite_eq_right (show ¬ (196608≤197120+2*index ∧ 197120+2*index<196627) by omega),
      ite_eq_right (show 197120+2*index≠196864 by omega),ite_eq_right (show 197120+2*index≠196865 by omega),
      ite_eq_left (show 197120≤197120+2*index ∧ 197120+2*index<262142 by omega)]
    simp only [lowIndex,lowParity,found,Option.map_some,Option.getD_some,ite_true]
  have high : fullImageEventBiosMemory base world (BitVec.ofNat 20 (197120+2*index)+1)=BitVec.ofNat 8 (key.word.toNat/256) := by
    simp only [fullImageEventBiosMemory,next]
    rw [ite_eq_right (show ¬ (88≤197120+2*index+1 ∧ 197120+2*index+1<92) by omega),
      ite_eq_right (show ¬ (196608≤197120+2*index+1 ∧ 197120+2*index+1<196627) by omega),
      ite_eq_right (show 197120+2*index+1≠196864 by omega),ite_eq_right (show 197120+2*index+1≠196865 by omega),
      ite_eq_left (show 197120≤197120+2*index+1 ∧ 197120+2*index+1<262142 by omega)]
    simp only [highIndex,highParity,found,Option.map_some,Option.getD_some,ite_false]
  unfold read16
  rw [low,high]
  apply BitVec.eq_of_toNat_eq
  have bounded := key.word.isLt
  simp only [BitVec.toNat_ofNat]
  omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImageEventBiosMemory_key_word
