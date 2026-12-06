import SectorLisp.X86.GetTokenTraceHeads
import SectorLisp.X86.BiosFirmwareWitness

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
set_option autoImplicit false

/-- Independent ABI condition for every actual terminating keyboard handler
path at this input state. It speaks only about INT/firmware/IRET/service data,
not a successful interpreter or token result. Finite termination comes from
the observed raw call; this condition supplies its missing preservation. -/
structure KeyboardFirmwareAssumption (before : State) (world : BiosWorld) : Prop where
  preservation : ∀ (image : Word) (firmwareCount : Nat) (exited : State) (after : BiosWorld) (key : BiosKey),
    FlagsImage before.flags image →
    ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 22) 2 image) exited →
    ArchitectureCore.decode (fetch exited)=some (.iret,1) →
    BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world after (.keyboard key) →
    KeyboardFirmwareFrame before exited image

/-- Reconstruct the finite firmware witness from the actual raw call.
The event/vector compatibility fixes INT16; the independent ABI is applied
to that same firmware body and exit. No replacement handler is selected. -/
theorem keyboard_call_witness {count : Nat} {before middle : State} {world next : BiosWorld} {key : BiosKey}
    (assumption : KeyboardFirmwareAssumption before world)
    (call : BiosMachineCall count before middle world next (.keyboard key)) :
    ∃ witness : KeyboardFirmwareWitness before world,
      count=witness.firmwareCount+2 ∧ middle=iretData witness.exited ∧ next=witness.after ∧ key=witness.key := by
  cases call with
  | @run before exited world after event vector image firmwareCount decoded valid firmware returned service compatible =>
    have vectorEqual : vector=BitVec.ofNat 8 22 := compatible
    have body : ArchitectureCore.Steps firmwareCount (interruptData before (BitVec.ofNat 8 22) 2 image) exited := by
      simpa only [vectorEqual] using firmware
    have observation : BiosService (interruptData before (BitVec.ofNat 8 22) 2 image) exited world next (.keyboard key) := by
      simpa only [vectorEqual] using service
    have frame := assumption.preservation image firmwareCount exited next key valid body returned observation
    exact ⟨⟨image,firmwareCount,exited,next,key,valid,body,returned,observation,frame⟩,rfl,rfl,rfl,rfl⟩

/-- Extract the real keyboard witness and the untouched remaining execution
at98. Counts, processed key, event list, CPU exit and external queue state all
come from the raw trace; preservation comes from the explicit BIOS ABI. -/
theorem get_token_trace_keyboard_witness {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=98) (nonempty : count≠0)
    (assumption : KeyboardFirmwareAssumption before world)
    (run : BiosExecution count before out world after events) :
    ∃ (witness : KeyboardFirmwareWitness before world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=witness.firmwareCount+2+remaining ∧ events=.keyboard witness.key::tailEvents ∧
      BiosExecution remaining (iretData witness.exited) out witness.after after tailEvents := by
  obtain ⟨callCount,remaining,middle,next,key,tailEvents,countEqual,eventList,call,minimum,tail⟩ :=
    get_token_trace_keyboard_head code entry nonempty run
  obtain ⟨witness,witnessCount,witnessExit,witnessAfter,witnessKey⟩ := keyboard_call_witness assumption call
  refine ⟨witness,remaining,tailEvents,?_,?_,?_⟩
  · rw [countEqual,witnessCount]
  · rw [eventList,witnessKey]
  · rw [witnessExit,witnessAfter] at tail
    exact tail

end SectorLisp.X86

#print axioms SectorLisp.X86.keyboard_call_witness
#print axioms SectorLisp.X86.get_token_trace_keyboard_witness
