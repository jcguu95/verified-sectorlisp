import SectorLisp.X86.BiosExecutionInversion
import SectorLisp.X86.GetTokenSites

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Fixed GetToken consumed bytes determine the raw RuntimeCore decoder,
with no hypothesis about mutable lookahead RAM or a chosen successful run. -/
theorem get_token_trace_decode {st : State} (code : RuntimeCodeLoaded st) (site : GetTokenSite)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset site)) :
    RuntimeCore.decode (fetch st)=some (getTokenSiteInstruction site,getTokenSiteLength site) := by
  have consumed := fetch_runtime_prefix code (getTokenSiteOffset site) (getTokenSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have recognized := get_token_site_certificate site ((fetch st).drop (getTokenSiteLength site))
  rw [← consumed,List.take_append_drop] at recognized
  exact recognized

/-- Invert any positive raw BIOS-annotated execution at a real non-INT
GetToken site. The next state and actual AF are extracted from that run,
not supplied as a selected loop path or interpreter output. -/
theorem get_token_trace_cpu_head {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (site : GetTokenSite)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset site))
    (nonempty : count≠0) (run : BiosExecution count st out world after events) :
    ∃ auxiliary tailCount, count=tailCount+1 ∧
      BiosExecution tailCount (RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) st)
        out world after events := by
  obtain ⟨tailCount,middle,equal,first,tail⟩ :=
    bios_execution_cpu_head (get_token_trace_decode code site entry) nonempty run
  obtain ⟨auxiliary,same⟩ := get_token_site_actual code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,tailCount,equal,tail⟩

/-- At real INT98 the raw execution supplies its finite firmware call,
event, intermediate CPU/world states and the untouched remaining trace.
Independent ABI conditions must still be attached to that extracted call. -/
theorem get_token_trace_keyboard_head {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=98) (nonempty : count≠0)
    (run : BiosExecution count st out world after events) :
    ∃ callCount tailCount middle next key tailEvents,
      count=callCount+tailCount ∧ events=.keyboard key::tailEvents ∧
      BiosMachineCall callCount st middle world next (.keyboard key) ∧ 2≤callCount ∧
      BiosExecution tailCount middle out next after tailEvents := by
  have decoded := ArchitectureCore.runtime_decode_window code 98 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .keyboard)
  obtain ⟨callCount,tailCount,middle,next,event,tailEvents,equal,eventList,call,minimum,tail⟩ :=
    bios_execution_interrupt_head decoded nonempty run
  obtain ⟨key,eventSame⟩ := bios_keyboard_call_event decoded call
  cases eventSame
  exact ⟨callCount,tailCount,middle,next,key,tailEvents,equal,eventList,call,minimum,tail⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_trace_decode
#print axioms SectorLisp.X86.get_token_trace_cpu_head
#print axioms SectorLisp.X86.get_token_trace_keyboard_head
