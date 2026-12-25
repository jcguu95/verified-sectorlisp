import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageConsHeapRepresentation

/- Memory outside the interpreter boot segment is an explicit output frame.
Each producer must prove its actual writes; an arbitrary execution does not
imply this predicate. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def FullImageFirmwareMemoryFrame (before out : State) : Prop :=
  ∀ point : Address, (point.toNat<31744 ∨ 97280≤point.toNat) →
    out.memory point=before.memory point

theorem FullImageFirmwareMemoryFrame.refl (st : State) :
    FullImageFirmwareMemoryFrame st st := by intro point outside; rfl

theorem FullImageFirmwareMemoryFrame.trans {before middle out : State}
    (first : FullImageFirmwareMemoryFrame before middle)
    (second : FullImageFirmwareMemoryFrame middle out) :
    FullImageFirmwareMemoryFrame before out := by
  intro point outside
  exact (second point outside).trans (first point outside)

theorem FullImageFirmwareMemoryFrame.of_memory {before out : State}
    (same : out.memory=before.memory) : FullImageFirmwareMemoryFrame before out := by
  intro point outside
  exact congrFun same point

theorem FullImageFirmwareMemoryFrame.teletype {before out : State}
    (frame : FullImageFirmwareMemoryFrame before out)
    (loaded : FullImageTeletypeStubLoaded before) : FullImageTeletypeStubLoaded out := by
  constructor
  · exact (frame _ (Or.inl (by decide))).trans loaded.vector0
  · exact (frame _ (Or.inl (by decide))).trans loaded.vector1
  · exact (frame _ (Or.inl (by decide))).trans loaded.vector2
  · exact (frame _ (Or.inl (by decide))).trans loaded.vector3
  · exact (frame _ (Or.inr (by decide))).trans loaded.stub

theorem fullImage_firmware_cons_memory_frame {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) (bx : st.regs .bx=2)
    (capacity : next+1<8192) : FullImageFirmwareMemoryFrame st (cons6 st) := by
  obtain ⟨first,second⟩ := fullImageCons_field_addresses represented bx capacity
  have firstNext := address_next_toNat (show (consFirst st).toNat+1<1048576 by omega)
  have secondNext := address_next_toNat (show (consSecond st).toNat+1<1048576 by omega)
  intro point outside
  apply cons_frame <;> apply address_ne_of_toNat_ne <;> omega

end SlispCompiler.Correctness
