import SectorLisp.X86.GetTokenAppendResources
import SectorLisp.X86.GetObjectTokenPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- READ's own CALL adds two bytes before GetToken's eight-byte BIOS region.
All append inputs are stated in the original caller RAM. -/
structure GetObjectAppendResources (semantic : AssemblyLisp.EvalState) (before : State)
    (scratch finish : Nat) (token : List Byte) : Prop where
  intern : InternAppendResources semantic before scratch finish token
  scanSeparate : finish+token.length+1<(before.regs .sp).toNat-10

/-- The actual182 CALL derives the complete GetToken append resources.
Its two-byte save is disjoint from the initial next-empty byte, and the
called stack floor is derived arithmetically from the real SP decrement. -/
theorem get_object_token_call_append_resources {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish : Nat} {token : List Byte}
    (resources : GetObjectAppendResources semantic before scratch finish token)
    (entry : before.ip=182) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768) :
    GetTokenAppendResources semantic (getObjectTokenCall before) scratch finish token := by
  have regs := get_object_token_call_registers before
  have stackNat : ((getObjectTokenCall before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [regs.1]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have intern : InternAppendResources semantic (getObjectTokenCall before) scratch finish token := by
    refine ⟨resources.intern.sourceEnd,resources.intern.destinationEnd,resources.intern.codeSeparate,
      resources.intern.tokenSeparate,?_,resources.intern.fields,?_⟩
    · rw [stackNat]
      have separate := resources.scanSeparate
      omega
    · rw [regs.2.2.1]
      have point : (physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))).toNat=
          31744+finish+token.length+1 := by
        rw [ds,physical_boot_toNat]
        simp only [BitVec.toNat_ofNat]
        have bound := resources.intern.destinationEnd
        omega
      have frame := get_object_token_call_byte_frame entry ss (by omega) upper
        (point := physical (before.segments .ds) (BitVec.ofNat 16 (finish+token.length+1)))
        (Or.inl (by rw [point]; have separate := resources.scanSeparate; omega))
      exact frame.trans resources.intern.empty
  exact ⟨intern,by rw [stackNat]; have separate := resources.scanSeparate; omega⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_call_append_resources
