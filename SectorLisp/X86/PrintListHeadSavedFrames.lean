import SectorLisp.X86.PrintListHeadPrelude
import SectorLisp.X86.PrintPutCharacter
import SectorLisp.X86.PrintReturnPost

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

private theorem head_saved_offsets {before : State} (lower : 524≤(before.regs .sp).toNat) :
    (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 ∧
    ((printListHeadCall before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
  have first : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have second : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [first]; omega)
  refine ⟨first,?_⟩
  rw [(print_list_head_registers before).1,second,first]
  omega

/-- Conditional composition frame for a recursive head whose actual return
post has been proved. It derives131 from CALL128's saved word rather than
assuming the head's endpoint. The mutual semantic induction must separately
provide the child execution and this shared post. -/
theorem print_list_head_child_return {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world between after : BiosWorld} (entry : before.ip=124) (ss : before.segments .ss=0x7c0)
    (lower : 524≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between)
    (child : PrintReturnPost context reserve registers requests middle out between after) :
    out.ip=131 ∧ out.regs .sp=before.regs .sp-2 := by
  have offsets := head_saved_offsets lower
  have same := print_name_caller_word separator.segments ss separator.bytes
    (offset := (printListHeadCall before).regs .sp) (Nat.le_refl _)
    (by rw [offsets.2]; omega)
  have saved : loadWord middle .ss (middle.regs .sp)=131 := by
    rw [separator.stack,same]
    exact print_list_head_return_word entry
  have cancel : (before.regs .sp-2-2)+2=before.regs .sp-2 := by
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  refine ⟨child.returned.trans saved,?_⟩
  rw [child.stack,separator.stack,(print_list_head_registers before).1]
  exact cancel

/-- The saved CDR is above both character and child save areas. Its final
word is derived from PUSH124's actual DS source, with no guessed tail pointer. -/
theorem print_list_head_child_saved_tail {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world between after : BiosWorld} (entry : before.ip=124) (ss : before.segments .ss=0x7c0)
    (lower : 524≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between)
    (child : PrintReturnPost context reserve registers requests middle out between after) :
    loadWord out .ss (before.regs .sp-2)=loadWord before .ds (before.regs .bx+before.regs .si) := by
  have offsets := head_saved_offsets lower
  have middleSS : middle.segments .ss=0x7c0 := (congrFun separator.segments .ss).trans ss
  have middleSP : (middle.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [separator.stack,offsets.2]
  have childSame := print_return_caller_word child middleSS (offset := before.regs .sp-2)
    (by rw [middleSP,offsets.1]; omega) (by rw [offsets.1]; omega)
  have separatorSame := print_name_caller_word separator.segments ss separator.bytes
    (offset := before.regs .sp-2) (by rw [offsets.2,offsets.1]; omega)
    (by rw [offsets.1]; omega)
  rw [childSame,separatorSame]
  exact print_list_head_saved_tail entry ss (by omega) upper

/-- Four prelude bytes, the eight-byte character prefix and a child reserve
compose to reserve+4 when reserve>=8. This is a byte-frame composition fact,
not a supplied recursive termination or machine-execution oracle. -/
theorem print_list_head_child_bytes {context : PrintContext} {reserve : Nat}
    {registers : PrintRegisters} {requests : List TeletypeRequest} {before middle out : State}
    {world between after : BiosWorld} (entry : before.ip=124) (ss : before.segments .ss=0x7c0)
    (lower : 524≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (budget : 8≤reserve)
    (separator : PrintPutCharacterPost context (printListHeadCall before) middle world between)
    (child : PrintReturnPost context reserve registers requests middle out between after)
    {point : Address} (protection : PrintBootProtected (reserve+4) before point) :
    out.memory point=before.memory point := by
  have offsets := head_saved_offsets lower
  have middleSP : (middle.regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [separator.stack,offsets.2]
  have childProtected : PrintBootProtected reserve middle point := by
    unfold PrintBootProtected
    rw [middleSP]
    rcases protection with ⟨boot,bound,outside⟩
    refine ⟨boot,bound,?_⟩
    rcases outside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have separatorProtected : PrintNameBootProtected (printListHeadCall before) point := by
    unfold PrintNameBootProtected
    rw [offsets.2]
    rcases protection with ⟨boot,bound,outside⟩
    refine ⟨boot,bound,?_⟩
    rcases outside with left | right
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have preludeOutside : point.toNat<31744+((before.regs .sp).toNat-4) ∨
      31744+(before.regs .sp).toNat≤point.toNat := by
    rcases protection.2.2 with left | right
    · exact Or.inl (by omega)
    · exact Or.inr right
  exact (child.bytes point childProtected).trans
    ((separator.bytes point separatorProtected).trans
      (print_list_head_byte_frame entry ss (by omega) upper preludeOutside))

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_head_child_return
#print axioms SectorLisp.X86.print_list_head_child_saved_tail
#print axioms SectorLisp.X86.print_list_head_child_bytes
