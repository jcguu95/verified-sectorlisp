import SlispCompiler.Correctness.FullImageKeyboardQueueCursorUpdate
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 500000
/- Actual private cursor write preserves all key words and the remaining
queue representation. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_tail_key_word_frame {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (offset : Word) (lower : 512≤offset.toNat) :
    read16 (fullImageKeyboardRestoreDs st).memory (physical fullImageKeyboardQueueSegment offset)=
      read16 st.memory (physical fullImageKeyboardQueueSegment offset) := by
  have target : (physical (st.segments .ds) 256).toNat=196864 := by rw [ds,fullImage_keyboard_private_address];rfl
  have point := fullImage_keyboard_private_address offset
  have upper := offset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment offset).toNat+1<1048576 by omega)
  change read16 (write16 st.memory (physical (st.segments .ds) 256) ((fullImageKeyboardAdvance st).regs .di))
      (physical fullImageKeyboardQueueSegment offset)=_
  unfold read16
  rw [write16_interval_frame (address:=physical (st.segments .ds) 256)
    (lower:=196864) (upper:=196866) (by rw [target];omega) (by rw [target];omega) (by rw [target];omega) (Or.inr (by omega)),
    write16_interval_frame (address:=physical (st.segments .ds) 256)
    (lower:=196864) (upper:=196866) (by rw [target];omega) (by rw [target];omega) (by rw [target];omega) (Or.inr (by omega))]

theorem fullImage_keyboard_queue_body_key_word_frame {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) (offset : Word) (lower : 512≤offset.toNat) :
    read16 (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).memory (physical fullImageKeyboardQueueSegment offset)=
      read16 st.memory (physical fullImageKeyboardQueueSegment offset) := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  exact (fullImage_keyboard_queue_tail_key_word_frame pref.2.2.1 offset lower).trans (pref.2.2.2.2.2.2 offset)

/-- Cursor+2 and the actual remaining RAM key words again represent the
remaining processed input; this permits repeated calls without a queue oracle. -/
theorem fullImage_keyboard_queue_body_remaining_keys {st : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) (bx : st.regs .bx=2)
    (rep : FullImageKeyboardQueueRep st world cursor) (available : world.keys=key::remaining) :
    FullImageKeyboardQueueRep (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st))
      {world with keys:=remaining} (cursor+2) := by
  have length : world.keys.length=remaining.length+1 := by rw [available];rfl
  have lower := rep.2.1
  have upper := rep.2.2.1
  rw [length] at upper
  have cursorNat : (cursor+2).toNat=cursor.toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · change read16 (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).memory
      (physical fullImageKeyboardQueueSegment 256)=cursor+2
    have actual := fullImage_keyboard_queue_body_cursor loaded cs ss entry rep.1
    rw [bx] at actual;exact actual
  · rw [cursorNat];omega
  · change (cursor+2).toNat+2*remaining.length≤65534
    rw [cursorNat];omega
  · intro index next selected
    have indexBound := (List.getElem?_eq_some_iff.mp selected).choose
    change index<remaining.length at indexBound
    have original : world.keys[index+1]?=some next := by rw [available];exact selected
    have wordBound : 512≤(cursor+BitVec.ofNat 16 (2*(index+1))).toNat := by
      have count : 2*(index+1)<65536 := by omega
      have total : cursor.toNat+2*(index+1)<65536 := by omega
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt count,Nat.mod_eq_of_lt total]
      omega
    have frame := fullImage_keyboard_queue_body_key_word_frame loaded cs ss entry _ wordBound
    have value := rep.2.2.2 (index+1) next original
    have offset : cursor+2+BitVec.ofNat 16 (2*index)=cursor+BitVec.ofNat 16 (2*(index+1)) := by
      rw [BitVec.add_assoc]
      have sum : (2 : Word)+BitVec.ofNat 16 (2*index)=BitVec.ofNat 16 (2*(index+1)) := by
        change BitVec.ofNat 16 2+BitVec.ofNat 16 (2*index)=_
        rw [BitVec.ofNat_add_ofNat]
        congr 1;omega
      rw [sum]
    rw [offset];exact frame.trans value
end SlispCompiler.Correctness
