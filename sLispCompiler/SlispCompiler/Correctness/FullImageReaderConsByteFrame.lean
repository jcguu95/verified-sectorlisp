import SlispCompiler.Correctness.FullImageConsRuntimeRepresentation
import SlispCompiler.Correctness.FullImageFreshGcFinalBytes
import SlispCompiler.Correctness.FullImageEchoQueueReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual two field stores preserve executable code and independent BIOS RAM.
   Initial DataBytesLoaded is not a reader invariant after Intern.
   Aided by Muse Spark and Codex. -/
theorem fullImage_reader_cons_code {text : String} {image : Image} {before : State}
    (compiled : Full.compile text=.ok image) (ds : before.segments .ds=0x7c0)
    (runtime : RuntimePatchesLoaded image before) (native : CodeBytesLoaded image before) :
    RuntimePatchesLoaded image (cons6 before) ∧ CodeBytesLoaded image (cons6 before) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  let first := setMemory before (write16 before.memory (consFirst before) (before.regs .di))
  have firstMemory : first.memory=write16 before.memory
      (physical (before.segments .ds) (before.regs .cx)) (before.regs .di) := rfl
  have firstDs : first.segments .ds=0x7c0 := ds
  have runtimeFirst := runtime.data_word_frame (after := first) addresses ds firstMemory
  have nativeFirst := native.fullImage_data_word_frame (after := first) addresses ds firstMemory
  have secondMemory : (cons6 before).memory=write16 first.memory
      (physical (first.segments .ds) (before.regs .bx+before.regs .cx)) (before.regs .ax) := by
    change (cons3 before).memory=write16 (write16 before.memory (consFirst before) (before.regs .di))
      (consSecond before) (before.regs .ax)
    exact cons3_memory before
  exact ⟨runtimeFirst.data_word_frame addresses firstDs secondMemory,
    nativeFirst.fullImage_data_word_frame addresses firstDs secondMemory⟩

/-- Both stores stay in the boot heap. Private queue and BIOS stub RAM are
outside this physical interval; their byte identities are not assumptions. -/
theorem fullImage_reader_cons_byte {before : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next) (bx : before.regs .bx=2) (capacity : next+1<8192)
    {point : Address} (outside : point.toNat<64512 ∨ 97281≤point.toNat) :
    (cons6 before).memory point=before.memory point := by
  obtain ⟨first,second⟩ := fullImageCons_field_addresses represented bx capacity
  have firstNext : (consFirst before+1).toNat=64512+4*next+1 := by
    rw [address_next_toNat (by rw [first];omega),first]
  have secondNext : (consSecond before+1).toNat=64512+4*next+3 := by
    rw [address_next_toNat (by rw [second];omega),second]
  apply cons_frame <;> apply address_ne_of_toNat_ne <;> first
    | (rw [first];rcases outside with low|high <;> omega)
    | (rw [second];rcases outside with low|high <;> omega)
    | (rw [firstNext];rcases outside with low|high <;> omega)
    | (rw [secondNext];rcases outside with low|high <;> omega)

/-- Complete actual queue, keyboard handler/vector and teletype stub survive
source cons allocation, with exactly the same external world and cursor. -/
theorem FullImageKeyboardEnvironment.reader_cons {before : State} {world : BiosWorld} {cursor : Word}
    {heap : Heap} {next : Nat} (keyboard : FullImageKeyboardEnvironment before world cursor)
    (represented : MachineHeap before heap next) (bx : before.regs .bx=2) (capacity : next+1<8192) :
    FullImageKeyboardEnvironment (cons6 before) world cursor := by
  have bytes (point : Address) (outside : point.toNat<64512 ∨ 97281≤point.toNat) :=
    fullImage_reader_cons_byte represented bx capacity outside
  have word (offset : Word) : read16 (cons6 before).memory (physical fullImageKeyboardQueueSegment offset)=
      read16 before.memory (physical fullImageKeyboardQueueSegment offset) := by
    have address := fullImage_keyboard_private_address offset
    have nextAddress : (physical fullImageKeyboardQueueSegment offset+1).toNat=196608+offset.toNat+1 := by
      rw [address_next_toNat (by rw [address];have h := offset.isLt;omega),address]
    unfold read16
    rw [bytes _ (Or.inr (by rw [address];omega)),bytes _ (Or.inr (by rw [nextAddress];omega))]
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,keyboard.queue.2.1,keyboard.queue.2.2.1,?_⟩
    · change read16 (cons6 before).memory (physical fullImageKeyboardQueueSegment 256)=cursor
      exact (word 256).trans keyboard.queue.1
    · intro index key found;rw [word];exact keyboard.queue.2.2.2 index key found
  · intro index bound
    rw [bytes _ (Or.inr (by rw [fullImage_keyboard_private_address];omega))]
    exact keyboard.code index bound
  · unfold FullImageKeyboardQueueVectorLoaded read16
    rw [bytes 88 (Or.inl (by decide)),bytes (88+1) (Or.inl (by decide)),
      bytes 90 (Or.inl (by decide)),bytes (90+1) (Or.inl (by decide))]
    exact keyboard.vector
  · constructor
    · rw [bytes 64 (Or.inl (by decide))];exact keyboard.stub.vector0
    · rw [bytes 65 (Or.inl (by decide))];exact keyboard.stub.vector1
    · rw [bytes 66 (Or.inl (by decide))];exact keyboard.stub.vector2
    · rw [bytes 67 (Or.inl (by decide))];exact keyboard.stub.vector3
    · rw [bytes _ (Or.inr (by decide))];exact keyboard.stub.stub
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_reader_cons_code
#print axioms SlispCompiler.Correctness.fullImage_reader_cons_byte
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.reader_cons
