import SectorLisp.X86.PrintFirmwareEnvironment
import SectorLisp.X86.PutCharUntilHeads

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Preservation-only environment condition for real resource-valid149
requests. The existing TeletypeFirmwareAssumption quantifies over the actual
terminating handler's image/body/exit/service; no printer result, selected
request, successful interpreter path or fixed firmware count is supplied. -/
structure PrintFirmwareAssumptions : Prop where
  teletype : ∀ (before : State) (world : BiosWorld), RuntimeCodeLoaded before → before.ip=149 →
    before.segments .cs=0x7c0 → before.segments .ss=0x7c0 →
    518≤(before.regs .sp).toNat → (before.regs .sp).toNat+1<32768 →
    TeletypeFirmwareAssumption (putCharRequestState before) world

/-- Finite availability and preservation of every actual compatible service
path are distinct explicit environment obligations. Neither implies the other.
This remains conditional on the selected firmware environment, rather than
asserting that arbitrary physical BIOS implementations satisfy these conditions. -/
structure PrintObservedFirmwareEnvironment : Prop where
  supply : PrintFirmwareEnvironment
  preservation : PrintFirmwareAssumptions

/-- Actual CR-prefix execution derives the second149 request's code, segments
and stack resources. The independent environment then applies to every actual
LF firmware path, not just the first supplied finite witness. -/
theorem print_observed_lf_assumption (environment : PrintFirmwareAssumptions)
    {before : State} {world : BiosWorld}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (cr : readByteReg before .al=BitVec.ofNat 8 13)
    (first : TeletypeFirmwareWitness (putCharRequestState before) world) (auxiliary : Bool) :
    TeletypeFirmwareAssumption
      (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after := by
  have moved := put_char_request_frame before
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun moved.2.2.2.1 .ss).trans ss,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact lower,
      by rw [moved.2.2.2.2.2 .sp (by decide)]; exact upper⟩
  have execution := put_char_cr_prefix_execution code entry cs requestLayout cr
    first.valid first.firmware first.returned first.service first.abi auxiliary
  have post := execution.2.2
  exact environment.teletype (putCharLfStart auxiliary first.exited) first.after post.code post.entry
    ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
    (by rw [post.stack]; exact lower) (by rw [post.stack]; exact upper)

/-- A generic actual service event at the real151 request is forced to be
teletype by the decoded vector. The same actual body supplies its finite witness,
and its ABI yields the complete returned request/queue/register/stack/byte frame.
No exact handler count or desired machine exit is assumed. -/
theorem print_observed_teletype_call (environment : PrintFirmwareAssumptions)
    {before actual : State} {world after : BiosWorld} {count : Nat} {event : BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (call : BiosMachineCall count (putCharRequestState before) actual world after event) :
    ∃ request : TeletypeRequest,
      event=.teletype request ∧
      PutCharBiosPost (putCharRequestState before) actual request world after ∧ 2≤count := by
  have decoded := (put_char_interrupt_request code entry).1
  have compatible := bios_machine_call_vector decoded call
  cases event with
  | keyboard key =>
    have different : BitVec.ofNat 8 16≠BitVec.ofNat 8 22 := by decide
    exact False.elim (different compatible)
  | teletype request =>
    have assumption := environment.teletype before world code entry cs ss lower upper
    obtain ⟨witness,countSame,stateSame,worldSame,requestSame⟩ := teletype_call_witness assumption call
    have moved := put_char_request_frame before
    have layout : InterruptLayout (putCharRequestState before) :=
      ⟨(congrFun moved.2.2.2.1 .ss).trans ss,
        by rw [moved.2.2.2.2.2 .sp (by decide)]; exact lower,
        by rw [moved.2.2.2.2.2 .sp (by decide)]; exact upper⟩
    have requestIp : (putCharRequestState before).ip=151 := by
      change before.ip+2=151
      rw [entry]
      rfl
    have requestCode : RuntimeCodeLoaded (putCharRequestState before) := code
    have post := (teletype_firmware_witness_execution witness layout requestCode requestIp).2.2
    refine ⟨request,rfl,?_,bios_machine_call_minimum call⟩
    rw [stateSame,worldSame,requestSame]
    exact post

/-- The actual first-stop151 service prefix retains its original firmware
count, requests, world and guarded tail. Its ABI comes from the common PRINT
environment; it never selects a convenient finite handler or printer output. -/
theorem print_observed_teletype_until (environment : PrintFirmwareAssumptions)
    {halt : State → Prop} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (nonempty : count≠0)
    (run : BiosExecutionUntil halt count (putCharRequestState before) out world after events) :
    ∃ (witness : TeletypeFirmwareWitness (putCharRequestState before) world)
      (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecutionUntil halt remaining (iretData witness.exited) out witness.after after tailEvents := by
  have requestIp : (putCharRequestState before).ip=151 := by
    change before.ip+2=151
    rw [entry]
    rfl
  have requestCode : RuntimeCodeLoaded (putCharRequestState before) := code
  exact put_char_until_teletype_witness requestCode requestIp nonempty
    (environment.teletype before world code entry cs ss lower upper) run

end SectorLisp.X86

#print axioms SectorLisp.X86.print_observed_lf_assumption
#print axioms SectorLisp.X86.print_observed_teletype_call
#print axioms SectorLisp.X86.print_observed_teletype_until
