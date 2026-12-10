import SectorLisp.X86.BiosExecutionUntilInversion
import SectorLisp.X86.PutCharBiosInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Actual output-site instruction inversion retains the same first-stop
tail and the original permitted AF choice. -/
theorem put_char_until_cpu_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)) (nonempty : count≠0)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st)
        out world after events := by
  have decoded := put_char_trace_decode code site entry
  obtain ⟨remaining,middle,equal,active,first,tail⟩ := bios_until_cpu_head decoded nonempty run
  obtain ⟨auxiliary,transition⟩ := first
  have same : RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st=middle := by
    simpa [RuntimeCore.stepWithAuxiliary,decoded] using transition
  rw [← same] at tail
  exact ⟨auxiliary,remaining,equal,tail⟩

private theorem put_char_until_call_event {count : Nat} {before out : State}
    {world after : BiosWorld} {event : BiosEvent}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt (BitVec.ofNat 8 16),2))
    (call : BiosMachineCall count before out world after event) : ∃ request, event=.teletype request := by
  have compatible := bios_machine_call_vector decoded call
  cases event with
  | teletype request => exact ⟨request,rfl⟩
  | keyboard key =>
    have different : BitVec.ofNat 8 16≠BitVec.ofNat 8 22 := by decide
    exact False.elim (different compatible)

/-- Actual INT151 supplies its same finite service call and first-stop tail.
The request is determined by that call, rather than a chosen output glyph. -/
theorem put_char_until_teletype_head {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=151) (nonempty : count≠0)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ callCount remaining middle next request tailEvents,
      count=callCount+remaining ∧ events=.teletype request::tailEvents ∧
      BiosMachineCall callCount st middle world next (.teletype request) ∧ 2≤callCount ∧
      BiosExecutionUntil halt remaining middle out next after tailEvents := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,equal,eventList,active,call,minimum,tail⟩ :=
    bios_until_interrupt_head decoded nonempty run
  obtain ⟨request,eventSame⟩ := put_char_until_call_event decoded call
  cases eventSame
  exact ⟨callCount,remaining,middle,next,request,tailEvents,equal,eventList,call,minimum,tail⟩

/-- Independent ABI applies to the original finite video-handler body.
The returned interpreter tail keeps its first-stop guard throughout. -/
theorem put_char_until_teletype_witness {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=151) (nonempty : count≠0)
    (assumption : TeletypeFirmwareAssumption before world)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ (witness : TeletypeFirmwareWitness before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecutionUntil halt remaining (iretData witness.exited) out witness.after after tailEvents := by
  obtain ⟨callCount,remaining,middle,next,request,tailEvents,countEqual,eventList,call,minimum,tail⟩ :=
    put_char_until_teletype_head code entry nonempty run
  obtain ⟨witness,witnessCount,witnessExit,witnessAfter,witnessRequest⟩ := teletype_call_witness assumption call
  refine ⟨witness,remaining,tailEvents,?_,?_,?_⟩
  · rw [countEqual,witnessCount]
  · rw [eventList,witnessRequest]
  · rw [witnessExit,witnessAfter] at tail
    exact tail

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_until_cpu_head
#print axioms SectorLisp.X86.put_char_until_teletype_head
#print axioms SectorLisp.X86.put_char_until_teletype_witness
