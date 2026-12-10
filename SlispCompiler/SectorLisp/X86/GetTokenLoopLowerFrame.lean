import SectorLisp.X86.GetTokenEchoLowerFrame
import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Both append/no-append loop prefixes preserve arbitrary protected low
bytes. The STOSB target lies in high scratch RAM, while the same real branch
frame supplies its ES and DI. Undefined XOR AF has no memory effect. -/
theorem get_token_loop_lower_frame {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool) (world : BiosWorld)
    {point : Address} (protection : TokenLowerProtected before point) :
    (tokenLoopPrefixState auxiliary before).memory point=before.memory point := by
  by_cases space : (readByteReg before .dl).toNat≤32
  · simp only [tokenLoopPrefixState,if_pos space]
    have run := get_token_loop_space_execution ready.representation ready.prefix ready.code entry space auxiliary world
    exact congrFun run.2.2.2.2.2.1.memory point
  · have dispatch := get_token_loop_dispatch_execution ready.code entry world
    have frame := dispatch.2.2.2.1
    have target : (physical ((getTokenLoopSkip before).segments .es) ((getTokenLoopSkip before).regs .di)).toNat=
        31744+(before.regs .di).toNat := by
      rw [frame.segments,ready.es,physical_boot_toNat,frame.registers .di (by decide)]
    have high := ready.heapSeparate
    have stackUpper := ready.upper
    have below := protection.2.2
    have apart : point≠physical ((getTokenLoopSkip before).segments .es) ((getTokenLoopSkip before).regs .di) := by
      intro equal
      have numeric := congrArg BitVec.toNat equal
      rw [target] at numeric
      omega
    simp only [tokenLoopPrefixState,if_neg space]
    change (getTokenStore (getTokenLoopSkip before)).memory point=before.memory point
    exact (get_token_store_byte_frame apart).trans (congrFun frame.memory point)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_lower_frame
