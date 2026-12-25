import SectorLisp.X86.KeyboardOriginalAvailabilityKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardQueueRam
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardOriginalAvailability FirmwareKeyboardOriginalService
open ContextualFirmwareDesignDraft

/-- Every remaining queue element is in real input RAM at its wrapping16-bit
cursor. This is an initial physical condition, independent of future traces. -/
def QueueInRam (memory : Memory) (cursor : Word) (keys : List BiosKey) : Prop :=
  ∀ index key, keys[index]?=some key →
    read16 memory (physical inputSegment (cursor+BitVec.ofNat 16 (2*index)))=key.word

structure LoadedQueueCompatible (before : State) (world : BiosWorld) : Prop where
  vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory
  loaded : HandlerCodeLoaded before.memory
  queue : QueueInRam before.memory
    (read16 before.memory (physical keyboardSegment 256)) world.keys

theorem queue_head {memory : Memory} {cursor : Word} {key : BiosKey} {tail : List BiosKey}
    (queue : QueueInRam memory cursor (key::tail)) :
    read16 memory (physical inputSegment cursor)=key.word := by
  simpa using queue 0 key (by simp)

theorem queue_tail {memory : Memory} {cursor : Word} {key : BiosKey} {tail : List BiosKey}
    (queue : QueueInRam memory cursor (key::tail)) :
    QueueInRam memory (cursor+2) tail := by
  intro index next present
  have value:=queue (index+1) next (by simpa using present)
  have offset : (cursor+2)+BitVec.ofNat 16 (2*index)=cursor+BitVec.ofNat 16 (2*(index+1)) := by
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 16 2+BitVec.ofNat 16 (2*index)=_
    rw [←BitVec.ofNat_add]
    congr 1
    omega
  rw [offset]
  exact value

theorem input_word_frame {before out : State} (frame : OutsideInterpreterWriteFrame before out)
    (cursor : Word) :
    read16 out.memory (physical inputSegment cursor)=read16 before.memory (physical inputSegment cursor) := by
  have location : (physical inputSegment cursor).toNat=524288+cursor.toNat := by
    change (524288+cursor.toNat)%1048576=_
    exact Nat.mod_eq_of_lt (by have bound:=cursor.isLt;omega)
  have next : (physical inputSegment cursor+1).toNat=524288+cursor.toNat+1 := by
    change ((physical inputSegment cursor).toNat+1)%1048576=_
    rw [location]
    exact Nat.mod_eq_of_lt (by have bound:=cursor.isLt;omega)
  unfold read16
  rw [frame _ (Or.inr (by rw [location];omega)),frame _ (Or.inr (by rw [next];omega))]

theorem cursor_word_frame {before out : State} (frame : OutsideInterpreterWriteFrame before out) :
    read16 out.memory (physical keyboardSegment 256)=read16 before.memory (physical keyboardSegment 256) := by
  unfold read16
  rw [frame _ (Or.inr (by decide)),frame _ (Or.inr (by decide))]

theorem queue_cpu {before out : State} {world : BiosWorld}
    (compatible : LoadedQueueCompatible before world)
    (frame : OutsideInterpreterWriteFrame before out) : LoadedQueueCompatible out world := by
  refine ⟨?_,?_,?_⟩
  · rcases compatible.vector with ⟨a,b,c,d⟩
    exact ⟨(frame _ (Or.inl (by decide))).trans a,(frame _ (Or.inl (by decide))).trans b,
      (frame _ (Or.inl (by decide))).trans c,(frame _ (Or.inl (by decide))).trans d⟩
  · intro offset bound
    have small : offset<48 := by simpa only [program_length] using bound
    have location : (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat=196608+offset := by
      change (196608+offset%65536)%1048576=_
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [frame _ (Or.inr (by rw [location];omega))]
    exact compatible.loaded offset bound
  · intro index key present
    rw [cursor_word_frame frame,input_word_frame frame]
    exact compatible.queue index key present

theorem queue_implies_head {before : State} {world : BiosWorld}
    (compatible : LoadedQueueCompatible before world) : LoadedKeyboardCompatible before world := by
  refine ⟨compatible.vector,compatible.loaded,?_⟩
  intro key tail equal
  have queue:=compatible.queue
  rw [equal] at queue
  exact queue_head queue

/-- Protected input bytes survive a completed keyboard body; the private
cursor is intentionally outside this byte frame and must be proved separately. -/
theorem safe_input_word_frame {before out : State}
    (frame : FirmwareByteFrame FirmwareKeyboardProtectedMemory.SafePoint before out)
    (cursor : Word) :
    read16 out.memory (physical inputSegment cursor)=read16 before.memory (physical inputSegment cursor) := by
  have location : (physical inputSegment cursor).toNat=524288+cursor.toNat := by
    change (524288+cursor.toNat)%1048576=_
    exact Nat.mod_eq_of_lt (by have bound:=cursor.isLt;omega)
  have next : (physical inputSegment cursor+1).toNat=524288+cursor.toNat+1 := by
    change ((physical inputSegment cursor).toNat+1)%1048576=_
    rw [location]
    exact Nat.mod_eq_of_lt (by have bound:=cursor.isLt;omega)
  unfold read16
  rw [frame _ (Or.inr ⟨by rw [location];omega,Or.inr (by rw [location];omega)⟩),
    frame _ (Or.inr ⟨by rw [next];omega,Or.inr (by rw [next];omega)⟩)]

/-- Advancing the actual private cursor by one word preserves compatibility
with the entire remaining queue, including16-bit cursor wraparound. -/
theorem queue_after_keyboard {before out : State} {world : BiosWorld}
    {key : BiosKey} {tail : List BiosKey} (compatible : LoadedQueueCompatible before world)
    (keys : world.keys=key::tail)
    (frame : FirmwareByteFrame FirmwareKeyboardProtectedMemory.SafePoint before out)
    (cursor : read16 out.memory (physical keyboardSegment 256)=
      read16 before.memory (physical keyboardSegment 256)+2) :
    LoadedQueueCompatible out {world with keys:=tail} := by
  refine ⟨?_,?_,?_⟩
  · rcases compatible.vector with ⟨a,b,c,d⟩
    exact ⟨(frame _ (Or.inl (by decide))).trans a,(frame _ (Or.inl (by decide))).trans b,
      (frame _ (Or.inl (by decide))).trans c,(frame _ (Or.inl (by decide))).trans d⟩
  · intro offset bound
    have small : offset<48 := by simpa only [program_length] using bound
    have location : (physical keyboardSegment (BitVec.ofNat 16 offset)).toNat=196608+offset := by
      change (196608+offset%65536)%1048576=_
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [frame _ (Or.inr ⟨by rw [location];omega,Or.inl (by rw [location];omega)⟩)]
    exact compatible.loaded offset bound
  · have queue:=compatible.queue
    rw [keys] at queue
    have remaining:=queue_tail queue
    intro index next present
    change read16 out.memory (physical inputSegment
      (read16 out.memory (physical keyboardSegment 256)+BitVec.ofNat 16 (2*index)))=next.word
    rw [cursor,safe_input_word_frame frame]
    exact remaining index next present

end SectorLisp.X86.FirmwareKeyboardQueueRam
#print axioms SectorLisp.X86.FirmwareKeyboardQueueRam.queue_tail
#print axioms SectorLisp.X86.FirmwareKeyboardQueueRam.queue_cpu
#print axioms SectorLisp.X86.FirmwareKeyboardQueueRam.queue_implies_head

#print axioms SectorLisp.X86.FirmwareKeyboardQueueRam.queue_after_keyboard
