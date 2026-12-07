import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.X86.GetObjectTokenPrelude
import SectorLisp.X86.GetListTokenPrelude
import SectorLisp.X86.GetListObjectPrelude
import SectorLisp.X86.GetListTailPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- A real PUSH writes only its decremented two-byte SS slot. Every original
spare-name byte below that slot survives; DS and SS alignment is explicit. -/
theorem reader_push_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit) (reg : Reg)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-2) :
    ReaderSpareBytes (execute (.push (.reg reg)) 1 st) frontier limit := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 lower upper
  have slot : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  let value : Word := if (.reg reg : Operand)=.reg .sp then st.regs .sp-2 else readOperand st (.reg reg)
  refine ⟨spare.ordered,spare.bounded,?_⟩
  intro offset above below
  change (storeWord st .ss (st.regs .sp-2) value).memory
    (physical (st.segments .ds) (BitVec.ofNat 16 offset))=0
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat<31744+(st.regs .sp-2).toNat := by
    rw [ds,physical_boot_toNat,slot]
    simp only [BitVec.toNat_ofNat]
    have bound := spare.bounded
    omega
  exact (stack_store_lower_byte layout value point).trans (spare.bytes offset above below)

/-- CALL's saved next-IP has the same precise SS store interval. The relative
branch target and saved return value do not change the spare-memory proof. -/
theorem reader_call_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit) (relative : Word) (length : Nat)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-2) :
    ReaderSpareBytes (execute (.callRelative relative) length st) frontier limit := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 lower upper
  have slot : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat _ 2 (by omega)
  refine ⟨spare.ordered,spare.bounded,?_⟩
  intro offset above below
  change (storeWord st .ss (st.regs .sp-2) (st.ip+BitVec.ofNat 16 length)).memory
    (physical (st.segments .ds) (BitVec.ofNat 16 offset))=0
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat<31744+(st.regs .sp-2).toNat := by
    rw [ds,physical_boot_toNat,slot]
    simp only [BitVec.toNat_ofNat]
    have bound := spare.bounded
    omega
  exact (stack_store_lower_byte layout (st.ip+BitVec.ofNat 16 length) point).trans (spare.bytes offset above below)

/-- The concrete READ182 CALL keeps all original spare-name bytes. -/
theorem get_object_token_call_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-2) :
    ReaderSpareBytes (getObjectTokenCall st) frontier limit :=
  reader_call_spare_bytes spare (BitVec.ofNat 16 0xff9d) 3 ds cs ss (by omega) upper separate

/-- The concrete GetList288 scanner CALL keeps the same spare interval. -/
theorem get_list_token_call_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-2) :
    ReaderSpareBytes (getListTokenCall st) frontier limit :=
  reader_call_spare_bytes spare (BitVec.ofNat 16 0xff33) 3 ds cs ss (by omega) upper separate

/-- The head CALL295 carries spare RAM into the prepared GetObject185. -/
theorem get_list_object_call_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-2) :
    ReaderSpareBytes (getListObjectCall st) frontier limit :=
  reader_call_spare_bytes spare (BitVec.ofNat 16 0xff8f) 3 ds cs ss (by omega) upper separate

/-- Both actual298 PUSH AX and299 CALL GetList retain the full spare interval.
Its four-byte separation covers both real SS stores and the derived callee SP. -/
theorem get_list_tail_call_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit)
    (ds : st.segments .ds=0x7c0) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 516≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (separate : limit<(st.regs .sp).toNat-4) :
    ReaderSpareBytes (getListTailCall st) frontier limit := by
  have saved : ReaderSpareBytes (getListSaveHead st) frontier limit :=
    reader_push_spare_bytes spare .ax ds cs ss (by omega) upper (by omega)
  have savedNat : ((getListSaveHead st).regs .sp).toNat=(st.regs .sp).toNat-2 := by
    change (st.regs .sp-2).toNat=(st.regs .sp).toNat-2
    exact word_decrement_toNat _ 2 (by omega)
  exact reader_call_spare_bytes saved (BitVec.ofNat 16 65522) 3 ds cs ss
    (by rw [savedNat]; omega) (by rw [savedNat]; omega) (by rw [savedNat]; omega)

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_push_spare_bytes
#print axioms SectorLisp.X86.reader_call_spare_bytes
#print axioms SectorLisp.X86.get_object_token_call_spare_bytes
#print axioms SectorLisp.X86.get_list_token_call_spare_bytes
#print axioms SectorLisp.X86.get_list_object_call_spare_bytes
#print axioms SectorLisp.X86.get_list_tail_call_spare_bytes
