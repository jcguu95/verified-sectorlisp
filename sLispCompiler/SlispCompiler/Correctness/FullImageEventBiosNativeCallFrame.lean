import SlispCompiler.Correctness.FullImageEventBiosNativeExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- The actual initial CALL writes only64510/64511; its firmware and input RAM
   frames follow from exact loader registers. Aided by Muse Spark and Codex. -/
theorem fullCompile_event_native_call_byte_frame {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld) (point : Address)
    (outside : point.toNat<64510 ∨ 64512≤point.toNat) :
    (nativeEntryAfterCall image (loadEventBiosImage image world)).memory point=
      (loadEventBiosImage image world).memory point := by
  have ss : (loadEventBiosImage image world).segments .ss=0x7c0 := by
    simp [loadEventBiosImage,loadBiosImage,loadImage,setMemory,
      (fullCompile_loaderCertificate compiled).addresses.dataSegment]
  have sp : (loadEventBiosImage image world).regs .sp=32768 := fullCompile_initial_stack_pointer compiled
  have address : physical ((loadEventBiosImage image world).segments .ss)
      ((loadEventBiosImage image world).regs .sp-2)=64510 := by rw [ss,sp];decide
  apply nativeEntryAfterCall_byte_frame
  · rw [address]
    intro equal
    have same := congrArg BitVec.toNat equal
    change point.toNat=64510 at same
    omega
  · rw [address]
    intro equal
    have same := congrArg BitVec.toNat equal
    change point.toNat=64511 at same
    omega

theorem fullCompile_event_native_call_private_word {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld) (offset : Word) :
    read16 (nativeEntryAfterCall image (loadEventBiosImage image world)).memory
      (physical fullImageKeyboardQueueSegment offset)=
    read16 (loadEventBiosImage image world).memory (physical fullImageKeyboardQueueSegment offset) := by
  have point := fullImage_keyboard_private_address offset
  have bound := offset.isLt
  have next := address_next_toNat (show (physical fullImageKeyboardQueueSegment offset).toNat+1<1048576 by omega)
  unfold read16
  rw [fullCompile_event_native_call_byte_frame compiled world _ (Or.inr (by omega)),
    fullCompile_event_native_call_byte_frame compiled world _ (Or.inr (by omega))]

theorem fullCompile_event_native_call_keyboard {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) (world : BiosWorld)
    (capacity : 512+2*world.keys.length≤65534) :
    FullImageKeyboardEnvironment (nativeEntryAfterCall image (loadEventBiosImage image world)) world 512 := by
  have old := loadEventBiosImage_keyboard_environment image world capacity
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,old.queue.2.1,old.queue.2.2.1,?_⟩
    · change read16 _ (physical fullImageKeyboardQueueSegment 256)=512
      rw [fullCompile_event_native_call_private_word compiled world];exact old.queue.1
    · intro index key found
      rw [fullCompile_event_native_call_private_word compiled world]
      exact old.queue.2.2.2 index key found
  · intro index bound
    rw [fullCompile_event_native_call_byte_frame compiled world _ (Or.inr (by rw [fullImage_keyboard_private_address];omega))]
    exact old.code index bound
  · constructor
    · change read16 _ 88=0
      unfold read16
      rw [fullCompile_event_native_call_byte_frame compiled world 88 (Or.inl (by decide)),
        fullCompile_event_native_call_byte_frame compiled world (88+1) (Or.inl (by decide))]
      exact old.vector.1
    · change read16 _ 90=fullImageKeyboardQueueSegment
      unfold read16
      rw [fullCompile_event_native_call_byte_frame compiled world 90 (Or.inl (by decide)),
        fullCompile_event_native_call_byte_frame compiled world (90+1) (Or.inl (by decide))]
      exact old.vector.2
  · constructor
    · rw [fullCompile_event_native_call_byte_frame compiled world 64 (Or.inl (by decide))];exact old.stub.vector0
    · rw [fullCompile_event_native_call_byte_frame compiled world 65 (Or.inl (by decide))];exact old.stub.vector1
    · rw [fullCompile_event_native_call_byte_frame compiled world 66 (Or.inl (by decide))];exact old.stub.vector2
    · rw [fullCompile_event_native_call_byte_frame compiled world 67 (Or.inl (by decide))];exact old.stub.vector3
    · rw [fullCompile_event_native_call_byte_frame compiled world _ (Or.inr (by decide))];exact old.stub.stub
theorem fullCompile_event_native_call_data {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState}
    (compiled : Full.compile text=.ok image) (world : BiosWorld)
    (names : FullImageCompilerNameFrontier image semantic) (finish : semantic.finish≤4096) :
    DataBytesLoaded image (nativeEntryAfterCall image (loadEventBiosImage image world)) := by
  have certificate := fullCompile_loaderCertificate compiled
  have loader := loaderCorrect text image compiled
  have old := loadEventBiosImage_data world certificate.addresses.dataSegment loader.2.2.2.2.2.2.2.2
  intro offset byte found
  have bounded := certificate.addresses.dataOffsets offset byte found
  have address : (physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [certificate.addresses.dataSegment]
    change (physical (0x7c0 : Word) (BitVec.ofNat 16 offset)).toNat=_
    rw [physical_boot_toNat]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bounded]
  have outside : (physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)).toNat<64510 ∨
      64512≤(physical (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)).toNat := by
    rw [address]
    by_cases high : 32768≤offset
    · exact Or.inr (by omega)
    · by_cases low : offset<471
      · exact Or.inl (by omega)
      · have below := names offset byte found (by omega) (by omega)
        exact Or.inl (by omega)
  rw [fullCompile_event_native_call_byte_frame compiled world _ outside]
  exact old offset byte found

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_native_call_byte_frame
#print axioms SlispCompiler.Correctness.fullCompile_event_native_call_private_word
#print axioms SlispCompiler.Correctness.fullCompile_event_native_call_keyboard

#print axioms SlispCompiler.Correctness.fullCompile_event_native_call_data
