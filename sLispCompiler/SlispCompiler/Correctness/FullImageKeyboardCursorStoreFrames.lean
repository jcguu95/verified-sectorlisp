import SlispCompiler.Correctness.FullImageKeyboardCursorStoreEvents
import SlispCompiler.Correctness.FullImageKeyboardQueueGlobalFrame
import SlispCompiler.Correctness.FullImageKeyboardQueueRemainingKeys
import SlispCompiler.Correctness.FullImageRead21InterruptFrames
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- The actual single cursor store preserves key RAM and shifts the queue.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_cursor_store_world_outside {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (point : Address)
    (outside : point.toNat<196864 ∨ 196866≤point.toNat) :
    fullImageKeyboardCursorStoreWorld st point=st.memory point := by
  change (storeWord st .ds 256 (st.regs .di)).memory point=st.memory point
  exact fullImage_keyboard_cursor_store_outside ds (st.regs .di) point outside

theorem fullImage_keyboard_cursor_store_word_outside {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (point : Address)
    (first : point.toNat<196864 ∨ 196866≤point.toNat)
    (second : (point+1).toNat<196864 ∨ 196866≤(point+1).toNat) :
    read16 (fullImageKeyboardCursorStoreWorld st) point=read16 st.memory point := by
  unfold read16
  rw [fullImage_keyboard_cursor_store_world_outside ds point first,
    fullImage_keyboard_cursor_store_world_outside ds (point+1) second]

theorem fullImage_keyboard_cursor_store_remaining_keys {st : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment)
    (pointer : st.regs .di=cursor+2)
    (rep : FullImageKeyboardQueueRep st world cursor) (available : world.keys=key::remaining) :
    FullImageKeyboardQueueRep (fullImageKeyboardCursorStoreArch st) {world with keys:=remaining} (cursor+2) := by
  have length : world.keys.length=remaining.length+1 := by rw [available];rfl
  have lower := rep.2.1
  have upper := rep.2.2.1
  rw [length] at upper
  have cursorNat : (cursor+2).toNat=cursor.toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide];omega
  refine ⟨?_,?_,?_,?_⟩
  · change read16 (fullImageKeyboardCursorStoreWorld st) (physical fullImageKeyboardQueueSegment 256)=cursor+2
    change read16 (write16 st.memory (physical (st.segments .ds) 256) (st.regs .di)) (physical fullImageKeyboardQueueSegment 256)=_
    rw [ds,write16_at];exact pointer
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
      rw [Nat.mod_eq_of_lt count,Nat.mod_eq_of_lt total];omega
    have point := fullImage_keyboard_private_address (cursor+BitVec.ofNat 16 (2*(index+1)))
    have pointNext := address_next_toNat (show (physical fullImageKeyboardQueueSegment (cursor+BitVec.ofNat 16 (2*(index+1)))).toNat+1<1048576 by
      rw [point];have bound:=(cursor+BitVec.ofNat 16 (2*(index+1))).isLt;omega)
    have frame := fullImage_keyboard_cursor_store_word_outside ds
      (physical fullImageKeyboardQueueSegment (cursor+BitVec.ofNat 16 (2*(index+1))))
      (Or.inr (by rw [point];omega)) (Or.inr (by rw [pointNext,point];omega))
    have value := rep.2.2.2 (index+1) next original
    have offset : cursor+2+BitVec.ofNat 16 (2*index)=cursor+BitVec.ofNat 16 (2*(index+1)) := by
      rw [BitVec.add_assoc]
      have sum : (2 : Word)+BitVec.ofNat 16 (2*index)=BitVec.ofNat 16 (2*(index+1)) := by
        change BitVec.ofNat 16 2+BitVec.ofNat 16 (2*index)=_
        rw [BitVec.ofNat_add_ofNat];congr 1;omega
      rw [sum]
    change read16 (fullImageKeyboardCursorStoreWorld st) (physical fullImageKeyboardQueueSegment (cursor+2+BitVec.ofNat 16 (2*index)))=next.word
    rw [offset];exact frame.trans value

theorem FullImageKeyboardEnvironment.cursor_store {st : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey}
    (keyboard : FullImageKeyboardEnvironment st world cursor)
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (pointer : st.regs .di=cursor+2)
    (available : world.keys=key::remaining) :
    FullImageKeyboardEnvironment (fullImageKeyboardCursorStoreArch st) {world with keys:=remaining} (cursor+2) := by
  have lowWord (point : Address) (low : point.toNat+1<196864) :
      read16 (fullImageKeyboardCursorStoreWorld st) point=read16 st.memory point :=
    fullImage_keyboard_cursor_store_word_outside ds point (Or.inl (by omega))
      (Or.inl (by rw [address_next_toNat (show point.toNat+1<1048576 by omega)];omega))
  refine ⟨fullImage_keyboard_cursor_store_remaining_keys ds pointer keyboard.queue available,?_,?_,?_⟩
  · intro index bound
    change (fullImageKeyboardCursorStoreWorld st (physical fullImageKeyboardQueueSegment (BitVec.ofNat 16 index))).toNat=_
    rw [fullImage_keyboard_cursor_store_world_outside ds _ (Or.inl (by
      rw [fullImage_keyboard_private_address];have small : index<19 := bound
      simp only [BitVec.toNat_ofNat];omega))]
    exact keyboard.code index bound
  · unfold FullImageKeyboardQueueVectorLoaded
    change read16 (fullImageKeyboardCursorStoreWorld st) 88=0 ∧ read16 (fullImageKeyboardCursorStoreWorld st) 90=fullImageKeyboardQueueSegment
    rw [lowWord 88 (by decide),lowWord 90 (by decide)];exact keyboard.vector
  · constructor
    · change fullImageKeyboardCursorStoreWorld st 64=_
      rw [fullImage_keyboard_cursor_store_world_outside ds 64 (Or.inl (by decide))];exact keyboard.stub.vector0
    · change fullImageKeyboardCursorStoreWorld st 65=_
      rw [fullImage_keyboard_cursor_store_world_outside ds 65 (Or.inl (by decide))];exact keyboard.stub.vector1
    · change fullImageKeyboardCursorStoreWorld st 66=_
      rw [fullImage_keyboard_cursor_store_world_outside ds 66 (Or.inl (by decide))];exact keyboard.stub.vector2
    · change fullImageKeyboardCursorStoreWorld st 67=_
      rw [fullImage_keyboard_cursor_store_world_outside ds 67 (Or.inl (by decide))];exact keyboard.stub.vector3
    · change fullImageKeyboardCursorStoreWorld st (physical 0xf000 512)=_
      rw [fullImage_keyboard_cursor_store_world_outside ds _ (Or.inr (by decide))];exact keyboard.stub.stub
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_world_outside
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_word_outside
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_remaining_keys
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.cursor_store
