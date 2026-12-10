import SectorLisp.X86.BiosExecutionUntilInversion
import SectorLisp.X86.GetTokenKeyboardInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Decode and invert a real GetToken instruction while retaining the same
first-stop tail. Only the actual allowed XOR AF is extracted. -/
theorem get_token_until_cpu_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (site : GetTokenSite)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset site))
    (nonempty : count≠0) (run : BiosExecutionUntil halt count st out world after events) :
    ∃ auxiliary tailCount, count=tailCount+1 ∧
      BiosExecutionUntil halt tailCount
        (RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) st)
        out world after events := by
  obtain ⟨tailCount,middle,equal,active,first,tail⟩ :=
    bios_until_cpu_head (get_token_trace_decode code site entry) nonempty run
  obtain ⟨auxiliary,same⟩ := get_token_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,tailCount,equal,tail⟩

/-- Actual INT98 supplies its original finite keyboard witness and the
first-stop tail. ABI is applied to that very firmware body; no handler or
interpreter result is selected independently of the observed execution. -/
theorem get_token_until_keyboard_witness {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98) (nonempty : count≠0)
    (assumption : KeyboardFirmwareAssumption before world)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ (witness : KeyboardFirmwareWitness before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.keyboard witness.key::tailEvents ∧
      BiosExecutionUntil halt remaining (iretData witness.exited) out witness.after after tailEvents := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,countEqual,eventList,active,call,minimum,tail⟩ :=
    bios_until_interrupt_head decoded nonempty run
  obtain ⟨key,eventSame⟩ := bios_keyboard_call_event decoded call
  cases eventSame
  obtain ⟨witness,witnessCount,witnessExit,witnessAfter,witnessKey⟩ := keyboard_call_witness assumption call
  refine ⟨witness,remaining,tailEvents,?_,?_,?_⟩
  · rw [countEqual,witnessCount]
  · rw [eventList,witnessKey]
  · rw [witnessExit,witnessAfter] at tail
    exact tail

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_cpu_head
#print axioms SectorLisp.X86.get_token_until_keyboard_witness
