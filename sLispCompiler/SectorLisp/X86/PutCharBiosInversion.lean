import SectorLisp.X86.PutCharTraceHeads
import SectorLisp.X86.BiosFirmwareWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
set_option autoImplicit false

/-- Independent ABI condition on actual terminating video-handler paths at
this input state. Preservation is about the actual entered machine state;
no glyph, desired request or successful interpreter output is assumed. -/
structure TeletypeFirmwareAssumption (before : State) (world : BiosWorld) : Prop where
  preservation : ∀ (image : Word) (firmwareCount : Nat) (exited : State) (after : BiosWorld) (request : TeletypeRequest),
    FlagsImage before.flags image →
    ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 16) 2 image) exited →
    ArchitectureCore.decode (fetch exited)=some (.iret,1) →
    BiosService (interruptData before (BitVec.ofNat 8 16) 2 image) exited world after (.teletype request) →
    PutCharFirmwareFrame before exited image

/-- Build the witness from the same actual BIOS chunk, applying its ABI to
that chunk's firmware/image/exit. The video request and finite body are both
extracted rather than selected from an interpreter output specification. -/
theorem teletype_call_witness {count : Nat} {before middle : State} {world next : BiosWorld} {request : TeletypeRequest}
    (assumption : TeletypeFirmwareAssumption before world)
    (call : BiosMachineCall count before middle world next (.teletype request)) :
    ∃ witness : TeletypeFirmwareWitness before world,
      count=witness.firmwareCount+2 ∧ middle=iretData witness.exited ∧ next=witness.after ∧ request=witness.request := by
  cases call with
  | @run before exited world after event vector image firmwareCount decoded valid firmware returned service compatible =>
    have vectorEqual : vector=BitVec.ofNat 8 16 := compatible
    have body : ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 16) 2 image) exited := by
      simpa only [vectorEqual] using firmware
    have observation : BiosService (interruptData before (BitVec.ofNat 8 16) 2 image) exited world next (.teletype request) := by
      simpa only [vectorEqual] using service
    have frame := assumption.preservation image firmwareCount exited next request valid body returned observation
    exact ⟨⟨image,firmwareCount,exited,next,request,valid,body,returned,observation,frame⟩,rfl,rfl,rfl,rfl⟩

/-- Attach independent ABI to the real INT151 call and retain its original
remaining trace, with exact firmware count, request and external state. -/
theorem put_char_trace_teletype_witness {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=151) (nonempty : count≠0)
    (assumption : TeletypeFirmwareAssumption before world)
    (run : BiosExecution count before out world after events) :
    ∃ (witness : TeletypeFirmwareWitness before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecution remaining (iretData witness.exited) out witness.after after tailEvents := by
  obtain ⟨callCount,remaining,middle,next,request,tailEvents,countEqual,eventList,call,minimum,tail⟩ :=
    put_char_trace_teletype_head code entry nonempty run
  obtain ⟨witness,witnessCount,witnessExit,witnessAfter,witnessRequest⟩ := teletype_call_witness assumption call
  refine ⟨witness,remaining,tailEvents,?_,?_,?_⟩
  · rw [countEqual,witnessCount]
  · rw [eventList,witnessRequest]
  · rw [witnessExit,witnessAfter] at tail
    exact tail

end SectorLisp.X86

#print axioms SectorLisp.X86.teletype_call_witness
#print axioms SectorLisp.X86.put_char_trace_teletype_witness
