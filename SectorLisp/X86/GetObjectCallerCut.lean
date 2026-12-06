import SectorLisp.X86.BiosExecutionUntilCut
import SectorLisp.X86.InternUntilHeads

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- The first READ marker is either the actual GetToken suffix entry118
or the original caller-return stack boundary. No Lisp result appears here. -/
def getObjectScanOrCaller (original current : State) : Prop :=
  current.ip=118 ∨ internCallerBoundary original current

/-- Extract the first real118 segment from one complete READ caller trace,
or expose the remaining control-flow obligation: the actual whole trace
returns without first reaching118. Each branch retains original CPU/firmware
witnesses. In particular, this theorem does not assume the scanner segment
exists and does not silently discard the early-return alternative. -/
theorem get_object_caller_scan_cut {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    (∃ (scanCount remaining : Nat) (stopped : State) (next : BiosWorld)
       (scanEvents tailEvents : List BiosEvent),
       count=scanCount+remaining ∧ events=scanEvents++tailEvents ∧ stopped.ip=118 ∧
       BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents ∧
       BiosExecutionPrefix (internCallerBoundary before) scanCount before stopped world next scanEvents ∧
       BiosExecutionUntil (internCallerBoundary before) remaining stopped out next after tailEvents) ∨
    BiosExecutionUntil (getObjectScanOrCaller before) count before out world after events := by
  classical
  have endpoint : getObjectScanOrCaller before out := Or.inr (bios_until_stopped run)
  obtain ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut run endpoint
  have marker : getObjectScanOrCaller before stopped := bios_until_stopped first
  by_cases scanEnd : stopped.ip=118
  · have scan : BiosExecutionUntil (fun state => state.ip=118) scanCount before stopped world next scanEvents :=
      bios_until_retarget first (fun state hit => Or.inl hit) scanEnd
    exact Or.inl ⟨scanCount,remaining,stopped,next,scanEvents,tailEvents,cost,eventOrder,scanEnd,scan,guarded,last⟩
  · have caller : internCallerBoundary before stopped := marker.resolve_left scanEnd
    obtain ⟨zero,same,worldSame,noEvents⟩ := bios_until_at_stop last caller
    subst remaining
    subst stopped
    subst next
    subst tailEvents
    have countEqual : count=scanCount := by omega
    have eventsEqual : events=scanEvents := by simpa only [List.append_nil] using eventOrder
    exact Or.inr (by simpa only [countEqual,eventsEqual] using first)

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_caller_scan_cut
