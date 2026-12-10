import SectorLisp.X86.GetTokenScanLowerFrame
import SectorLisp.X86.GetTokenEnterUntil
import SectorLisp.X86.GetTokenEntryResources
import SectorLisp.X86.GetTokenReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Low-byte preservation begins at actual86. MOV DI,CX changes no memory
and preserves SP, so the real empty loop invariant transports the same byte. -/
theorem get_token_procedure_scan_lower_frame {semantic : AssemblyLisp.EvalState}
    {before stopped : State} {world after : BiosWorld} {finish count : Nat}
    {records : List (Nat × List Byte)} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*semantic.data.next) records finish)
    (rep : EvalMemoryRep semantic before) (scan : SymbolScanRep before 0 records finish)
    (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-8)
    (tableSeparate : finish<(before.regs .sp).toNat-8)
    (run : BiosExecutionUntil (fun state => state.ip=118) count before stopped world after events)
    {point : Address} (protection : TokenLowerProtected before point) :
    stopped.memory point=before.memory point := by
  obtain ⟨remaining,countEqual,tail,loaded,pre⟩ :=
    get_token_until_enter code entry (bios_until_stopped run) run
  have ready := get_token_enter_ready rep scan code pre room forward cs es ss lower upper fields tableSeparate
  have protectedEntered : TokenLowerProtected (getTokenEnter before) point := by
    unfold TokenLowerProtected
    rw [pre.registers .sp (by decide)]
    exact protection
  exact (get_token_scan_lower_frame assumptions ready rfl pre.entry tail protectedEntered).trans
    (congrFun pre.memory point)

/-- Every actual118 store/XCHG/RET preserves a protected low byte, because
the only write is the high DI terminator. No prescribed final RAM byte is an
input; the complete actual suffix post supplies its exact memory expression. -/
theorem get_token_return_lower_frame {semantic : AssemblyLisp.EvalState} {stopped out : State}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic stopped scratch token records finish allowance)
    (entry : stopped.ip=118) (zero : readByteReg stopped .bh=0)
    (actual : ArchitectureCore.Steps 3 stopped out) (world : BiosWorld)
    {point : Address} (protection : TokenLowerProtected stopped point) :
    out.memory point=stopped.memory point := by
  have returned := get_token_return_execution ready.representation ready.prefix ready.destination zero
    ready.code entry ready.cs ready.ss ready.heapSeparate ready.upper world
  have actualPost := (returned.2.2.2 out actual).2.2
  have target : (physical (stopped.segments .ds) (stopped.regs .di)).toNat=
      31744+(stopped.regs .di).toNat := by
    rw [ready.representation.heap.ds,physical_boot_toNat]
  have apart : point≠physical (stopped.segments .ds) (stopped.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [target] at numeric
    have high := ready.heapSeparate
    have upper := ready.upper
    have below := protection.2.2
    omega
  rw [actualPost.memory]
  exact get_token_terminate_byte_frame apart

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_procedure_scan_lower_frame
#print axioms SectorLisp.X86.get_token_return_lower_frame
