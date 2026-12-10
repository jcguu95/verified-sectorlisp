import SectorLisp.X86.PutCharBiosCall
import SectorLisp.X86.PutCharEntry

namespace SectorLisp.X86

/-- The full-AX video ABI and actual MOVAH paired-byte preservation retain
submitted AL. It is not a desired rendered character or interpreter result. -/
theorem put_char_trace_character {before out : State} {request : TeletypeRequest} {world after : BiosWorld}
    (post : PutCharBiosPost (putCharRequestState before) out request world after) :
    readByteReg out .al=readByteReg before .al := by
  change BitVec.ofNat 8 ((out.regs .ax).toNat/1)=_
  rw [post.registers]
  exact readByteReg_write_paired before .ah _

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_trace_character
