import SlispCompiler.Correctness.FullNativeEntry
import SectorLisp.X86.GcStack

namespace SlispCompiler.Correctness

open SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- An address in the full compiler's execution segment is disjoint from both
bytes of an arbitrary stack word in the boot data segment.  This uses the
actual `0x2000`/`0x07c0` segment separation; it does not identify CS and SS. -/
theorem fullCodeAddress_stackWord_separated {offset : Nat}
    (offsetBound : offset < 65536) (stackOffset : Word) :
    let codeAddress := physical (BitVec.ofNat 16 0x2000)
      (BitVec.ofNat 16 offset)
    let stackAddress := physical (BitVec.ofNat 16 0x07c0) stackOffset
    codeAddress ≠ stackAddress ∧ codeAddress ≠ stackAddress + 1 := by
  have codeNat : (physical (BitVec.ofNat 16 0x2000)
      (BitVec.ofNat 16 offset)).toNat = 131072 + offset := by
    rw [fullCode_physical offsetBound]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (fullCode_range offsetBound)]
  have stackNat : (physical (BitVec.ofNat 16 0x07c0) stackOffset).toNat =
      31744 + stackOffset.toNat := by
    change (physical (0x07c0 : Word) stackOffset).toNat =
      31744 + stackOffset.toNat
    rw [physical_boot_toNat]
  have stackBus :
      (physical (BitVec.ofNat 16 0x07c0) stackOffset).toNat + 1 < 1048576 := by
    rw [stackNat]
    have := stackOffset.isLt
    omega
  have nextNat := address_next_toNat stackBus
  dsimp
  constructor
  · intro equal
    have same := congrArg BitVec.toNat equal
    rw [codeNat, stackNat] at same
    omega
  · intro equal
    have same := congrArg BitVec.toNat equal
    rw [codeNat] at same
    change 131072 + offset =
      (physical (BitVec.ofNat 16 0x07c0) stackOffset + (1 : Address)).toNat at same
    rw [nextNat, stackNat] at same
    omega

/-- The native near CALL's two-byte SS write preserves every address in the
full compiler's executable segment. -/
theorem nativeEntryAfterCall_fullCode_memory {image : Image} {machine : State}
    (ss : machine.segments .ss = BitVec.ofNat 16 0x07c0)
    {offset : Nat} (offsetBound : offset < 65536) :
    (nativeEntryAfterCall image machine).memory
        (physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset)) =
      machine.memory
        (physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset)) := by
  have separated := fullCodeAddress_stackWord_separated offsetBound
    (machine.regs .sp - 2)
  have afterSs : (nativeEntryAfterAx image machine).segments .ss =
      BitVec.ofNat 16 0x07c0 := by
    simpa [nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
      setIp, setReg] using ss
  have framed := stack_store_byte_frame
    (st := nativeEntryAfterAx image machine)
    (offset := machine.regs .sp - 2)
    (value := (nativeEntryAfterAx image machine).ip + BitVec.ofNat 16 3)
    (p := physical (BitVec.ofNat 16 0x2000) (BitVec.ofNat 16 offset))
    (by simpa [afterSs] using separated.1)
    (by simpa [afterSs] using separated.2)
  simpa [nativeEntryAfterCall, nativeEntryCallInstruction,
    nativeEntryAfterAx, nativeEntryAfterBx, RuntimeCore.execute,
    LogicCore.execute, FullCore.execute, execute, storeWord, setMemory,
    setIp, setReg, ss, BitVec.ofNat_add_ofNat] using framed

theorem nativeEntryAfterCall_codeBytesLoaded {image : Image} {machine : State}
    (certificate : FullCompilerLoaderCertificate image)
    (ss : machine.segments .ss = BitVec.ofNat 16 image.layout.segment)
    (loaded : CodeBytesLoaded image machine) :
    CodeBytesLoaded image (nativeEntryAfterCall image machine) := by
  intro i byte selected
  have indexBound : i < image.code.length :=
    List.getElem?_eq_some_iff.mp selected |>.1
  have offsetBound : image.layout.codeStart + i < 65536 := by
    have := certificate.addresses.codeBound
    omega
  rw [certificate.addresses.executionSegment,
    nativeEntryAfterCall_fullCode_memory
      (ss := by simpa [certificate.addresses.dataSegment] using ss) offsetBound]
  simpa [certificate.addresses.executionSegment] using loaded i byte selected

theorem nativeEntryAfterCall_runtimePatchesLoaded {image : Image}
    {machine : State} (certificate : FullCompilerLoaderCertificate image)
    (ss : machine.segments .ss = BitVec.ofNat 16 image.layout.segment)
    (loaded : RuntimePatchesLoaded image machine) :
    RuntimePatchesLoaded image (nativeEntryAfterCall image machine) := by
  intro offset byte member
  have offsetBound := certificate.addresses.runtimeOffsets offset byte member
  rw [certificate.addresses.executionSegment,
    nativeEntryAfterCall_fullCode_memory
      (ss := by simpa [certificate.addresses.dataSegment] using ss) offsetBound]
  simpa [certificate.addresses.executionSegment] using loaded offset byte member

theorem nativeEntryAfterCall_patchedRuntimeCodeLoaded {image : Image}
    {machine : State} (certificate : FullCompilerLoaderCertificate image)
    (ss : machine.segments .ss = BitVec.ofNat 16 image.layout.segment)
    (loaded : PatchedRuntimeCodeLoaded image machine) :
    PatchedRuntimeCodeLoaded image (nativeEntryAfterCall image machine) := by
  rcases loaded with ⟨byte, members, bytes⟩
  refine ⟨byte, members, ?_⟩
  intro offset offsetBound
  rw [certificate.addresses.executionSegment,
    nativeEntryAfterCall_fullCode_memory
      (ss := by simpa [certificate.addresses.dataSegment] using ss) (by omega)]
  simpa [certificate.addresses.executionSegment] using bytes offset offsetBound

/-- All executable-byte loader facts survive the genuine native near CALL. -/
theorem fullCompile_nativeEntryAfterCall_executableBytes {text : String}
    {image : Image} (compiled : Full.compile text = .ok image) :
    CodeBytesLoaded image
        (nativeEntryAfterCall image (loadBiosImage image)) ∧
    RuntimePatchesLoaded image
        (nativeEntryAfterCall image (loadBiosImage image)) ∧
    PatchedRuntimeCodeLoaded image
        (nativeEntryAfterCall image (loadBiosImage image)) := by
  have certificate := fullCompile_loaderCertificate compiled
  have loader := loaderCorrect text image compiled
  have ss : (loadBiosImage image).segments .ss =
      BitVec.ofNat 16 image.layout.segment := by
    simp [loadBiosImage, loadImage, setMemory]
  exact ⟨nativeEntryAfterCall_codeBytesLoaded certificate ss
      loader.2.2.2.2.2.2.1,
    nativeEntryAfterCall_runtimePatchesLoaded certificate ss
      loader.2.2.2.2.2.2.2.1,
    nativeEntryAfterCall_patchedRuntimeCodeLoaded certificate ss
      (fullCompile_loadBiosImage_patchedRuntime compiled)⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCodeAddress_stackWord_separated
#print axioms SlispCompiler.Correctness.nativeEntryAfterCall_fullCode_memory
#print axioms SlispCompiler.Correctness.fullCompile_nativeEntryAfterCall_executableBytes
