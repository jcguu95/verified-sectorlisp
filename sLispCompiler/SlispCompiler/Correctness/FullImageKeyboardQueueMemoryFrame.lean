import SlispCompiler.Correctness.FullImageKeyboardQueueProgram
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/- Actual boot stack stores cannot touch the independently loaded keyboard
segment or input queue. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_private_address (offset : Word) :
    (physical fullImageKeyboardQueueSegment offset).toNat=196608+offset.toNat := by
  have bound := offset.isLt
  change (196608+offset.toNat)%1048576=196608+offset.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem fullImage_keyboard_queue_boot_store_byte {st : State} {offset : Word}
    (ss : st.segments .ss=0x7c0) (value : Word) (point : Address) (outside : 97281≤point.toNat) :
    (storeWord st .ss offset value).memory point=st.memory point := by
  have address : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have upper := offset.isLt
  change write16 st.memory (physical (st.segments .ss) offset) value point=st.memory point
  exact write16_interval_frame (lower:=31744) (upper:=97281) (by rw [address];omega)
    (by rw [address];omega) (by rw [address];omega) (Or.inr outside)

theorem fullImage_keyboard_queue_boot_store_code {st : State} {offset : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (ss : st.segments .ss=0x7c0) (value : Word) :
    FullImageKeyboardQueueCodeLoaded (storeWord st .ss offset value) := by
  intro index bound
  rw [fullImage_keyboard_queue_boot_store_byte ss value _ (by rw [fullImage_keyboard_private_address];omega)]
  exact loaded index bound

theorem fullImage_keyboard_queue_boot_store_word {st : State} {offset : Word}
    (ss : st.segments .ss=0x7c0) (value : Word) (privateOffset : Word) :
    read16 (storeWord st .ss offset value).memory (physical fullImageKeyboardQueueSegment privateOffset)=
      read16 st.memory (physical fullImageKeyboardQueueSegment privateOffset) := by
  have point := fullImage_keyboard_private_address privateOffset
  have bound := privateOffset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment privateOffset).toNat+1<1048576 by omega)
  unfold read16
  rw [fullImage_keyboard_queue_boot_store_byte ss value _ (by omega),fullImage_keyboard_queue_boot_store_byte ss value _ (by omega)]
end SlispCompiler.Correctness
