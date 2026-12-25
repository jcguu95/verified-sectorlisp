import SlispCompiler.Correctness.FullImageEventBiosKeyMemory
import SlispCompiler.Correctness.FullImageEchoQueueReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Source input and its explicit RAM capacity imply the full initial queue.
   No successful execution is assumed. Aided by Muse Spark and Codex. -/
theorem loadEventBiosImage_keyboard_queue (image : Image) (world : BiosWorld)
    (capacity : 512+2*world.keys.length≤65534) :
    FullImageKeyboardQueueRep (loadEventBiosImage image world) world 512 := by
  refine ⟨?_,by decide,?_,?_⟩
  · change read16 (loadEventBiosImage image world).memory (physical fullImageKeyboardQueueSegment 256)=512
    exact loadEventBiosImage_keyboard_cursor image world
  · exact capacity
  · intro index key found
    have indexBound := (List.getElem?_eq_some_iff.mp found).choose
    change index<world.keys.length at indexBound
    have count : 2*index<65536 := by omega
    have total : 512+2*index<65536 := by omega
    have offsetNat : ((512 : Word)+BitVec.ofNat 16 (2*index)).toNat=512+2*index := by
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (512 : Word).toNat=512 by decide]
      rw [Nat.mod_eq_of_lt count,Nat.mod_eq_of_lt total]
    have address : physical fullImageKeyboardQueueSegment ((512 : Word)+BitVec.ofNat 16 (2*index))=
        BitVec.ofNat 20 (197120+2*index) := by
      apply BitVec.eq_of_toNat_eq
      rw [fullImage_keyboard_private_address,offsetNat]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 197120+2*index<1048576 by omega)]
      omega
    change read16 (fullImageEventBiosMemory (loadBiosImage image).memory world)
      (physical fullImageKeyboardQueueSegment ((512 : Word)+BitVec.ofNat 16 (2*index)))=key.word
    rw [address]
    exact fullImageEventBiosMemory_key_word _ world found (by omega)

theorem loadEventBiosImage_keyboard_environment (image : Image) (world : BiosWorld)
    (capacity : 512+2*world.keys.length≤65534) :
    FullImageKeyboardEnvironment (loadEventBiosImage image world) world 512 :=
  ⟨loadEventBiosImage_keyboard_queue image world capacity,
    loadEventBiosImage_keyboard_code image world,
    loadEventBiosImage_keyboard_vector image world,
    loadEventBiosImage_teletype_stub image world⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.loadEventBiosImage_keyboard_queue
#print axioms SlispCompiler.Correctness.loadEventBiosImage_keyboard_environment
