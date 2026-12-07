import SectorLisp.AssemblyRead

namespace SectorLisp.AssemblyReader

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A semantic reader consumes a bounded prefix of the original BIOS keys.
The final keys are the exact untouched suffix, not merely a shorter queue. -/
def ReaderQueueFrame (st out : ReaderState) : Prop :=
  ∃ consumed : Nat, consumed≤st.eval.world.keys.length ∧
    out.eval.world.keys=st.eval.world.keys.drop consumed

theorem reader_queue_frame_same {st out : ReaderState}
    (keys : out.eval.world.keys=st.eval.world.keys) : ReaderQueueFrame st out := by
  exact ⟨0,Nat.zero_le _,by simpa only [List.drop_zero] using keys⟩

theorem reader_queue_frame_trans {st middle out : ReaderState}
    (first : ReaderQueueFrame st middle) (second : ReaderQueueFrame middle out) : ReaderQueueFrame st out := by
  obtain ⟨firstCount,firstBound,firstQueue⟩ := first
  obtain ⟨secondCount,secondBound,secondQueue⟩ := second
  have remainingBound : secondCount≤st.eval.world.keys.length-firstCount := by
    simpa only [firstQueue,List.length_drop] using secondBound
  refine ⟨firstCount+secondCount,by omega,?_⟩
  have queue : out.eval.world.keys=(st.eval.world.keys.drop firstCount).drop secondCount := by
    rw [secondQueue,firstQueue]
  simpa [List.drop_drop,Nat.add_comm] using queue

theorem reader_queue_frame_scan {context : ReaderContext} {st : ReaderState} {result : X86.TokenScanResult}
    (observed : X86.scanToken st.pending [] st.eval.world.keys=some result) :
    ReaderQueueFrame st (scanState context st result) := by
  have progress := scan_state_queue (context := context) observed
  exact ⟨result.consumed,progress.2.1,progress.2.2⟩

macro "reader_queue_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH
    exact reader_queue_frame_trans (reader_queue_frame_scan observed) objectIH
  next =>
    intro st token different nonempty
    exact reader_queue_frame_same rfl
  next =>
    intro st out value events listRun listIH
    exact listIH
  next =>
    intro st result observed closing
    exact reader_queue_frame_scan observed
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH
    exact reader_queue_frame_trans
      (reader_queue_frame_trans (reader_queue_frame_trans (reader_queue_frame_scan observed) headIH) tailIH)
      (reader_queue_frame_same rfl)
))

theorem read_queue_frame {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : Read context st out value events) : ReaderQueueFrame st out := by
  refine Read.rec
    (motive_1 := fun st out value events _ => ReaderQueueFrame st out)
    (motive_2 := fun token st out value events _ => ReaderQueueFrame st out)
    (motive_3 := fun st out value events _ => ReaderQueueFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_queue_branches

theorem read_object_queue_frame {context : ReaderContext} {token : List X86.Byte}
    {st out : ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (run : ReadObject context token st out value events) : ReaderQueueFrame st out := by
  refine ReadObject.rec
    (motive_1 := fun st out value events _ => ReaderQueueFrame st out)
    (motive_2 := fun token st out value events _ => ReaderQueueFrame st out)
    (motive_3 := fun st out value events _ => ReaderQueueFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_queue_branches

theorem read_list_queue_frame {context : ReaderContext} {st out : ReaderState}
    {value : Ptr} {events : List X86.BiosEvent} (run : ReadList context st out value events) : ReaderQueueFrame st out := by
  refine ReadList.rec
    (motive_1 := fun st out value events _ => ReaderQueueFrame st out)
    (motive_2 := fun token st out value events _ => ReaderQueueFrame st out)
    (motive_3 := fun st out value events _ => ReaderQueueFrame st out)
    ?_ ?_ ?_ ?_ ?_ run
  reader_queue_branches

theorem reader_queue_length {st out : ReaderState} (frame : ReaderQueueFrame st out) :
    out.eval.world.keys.length≤st.eval.world.keys.length := by
  obtain ⟨consumed,bounded,queue⟩ := frame
  rw [queue,List.length_drop]
  omega

end SectorLisp.AssemblyReader

#print axioms SectorLisp.AssemblyReader.reader_queue_frame_same
#print axioms SectorLisp.AssemblyReader.reader_queue_frame_trans
#print axioms SectorLisp.AssemblyReader.reader_queue_frame_scan
#print axioms SectorLisp.AssemblyReader.read_queue_frame
#print axioms SectorLisp.AssemblyReader.read_object_queue_frame
#print axioms SectorLisp.AssemblyReader.read_list_queue_frame
#print axioms SectorLisp.AssemblyReader.reader_queue_length
