import SectorLisp.X86.GetListTokenPrelude
import SectorLisp.X86.GetTokenScanFinish

namespace SectorLisp.X86
set_option autoImplicit false

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- GetList's actual CALL save lies strictly below every original caller word.
Both bytes are protected, including the original GetList return address. -/
theorem get_list_token_call_caller_word {before : State} (entry : before.ip=288)
    (ss : before.segments .ss=0x7c0) (lower : 522≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) {offset : Word}
    (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord (getListTokenCall before) .ss offset=loadWord before .ss offset := by
  have point : (physical (before.segments .ss) offset).toNat=31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (before.segments .ss) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := get_list_token_call_byte_frame entry ss (by omega) upper
    (point := physical (before.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := get_list_token_call_byte_frame entry ss (by omega) upper
    (point := physical (before.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  change read16 (getListTokenCall before).memory (physical (before.segments .ss) offset)=
    read16 before.memory (physical (before.segments .ss) offset)
  unfold read16
  rw [first,second]

/-- The full GetToken caller-word post transports every original GetList
caller word through CALL, BIOS work and the actual token return suffix. -/
theorem get_list_token_return_caller_word {semantic : AssemblyLisp.EvalState}
    {before stopped returned : State} {after : BiosWorld} {scratch finish : Nat}
    {records : List (Nat × List Byte)} {result : TokenScanResult}
    (post : GetTokenScanReturnPost semantic (getListTokenCall before) stopped returned
      after scratch records finish result)
    (entry : before.ip=288) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    {offset : Word} (above : (before.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
    loadWord returned .ss offset=loadWord before .ss offset := by
  have decremented : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have calledAbove : ((getListTokenCall before).regs .sp).toNat≤offset.toNat := by
    rw [(get_list_token_call_registers before).1,decremented]
    omega
  exact (post.caller offset calledAbove bound).trans
    (get_list_token_call_caller_word entry ss lower upper above bound)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_token_call_caller_word
#print axioms SectorLisp.X86.get_list_token_return_caller_word
