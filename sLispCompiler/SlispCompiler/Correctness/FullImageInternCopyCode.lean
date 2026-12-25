import SlispCompiler.Correctness.FullImageInternSearchResources
import SectorLisp.X86.InternCopyFrames
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual REP source stores preserve the separate full code segment.
   Aided by Muse Spark and Codex. -/
theorem fullImage_intern_copy_code {text : String} {image : Image} {before : State}
    {scratch finish length : Nat} (compiled : Full.compile text=.ok image)
    (native : CodeBytesLoaded image before) (runtime : RuntimePatchesLoaded image before)
    (patched : PatchedRuntimeCodeLoaded image before)
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 finish)
    (count : before.regs .cx=BitVec.ofNat 16 (length+1))
    (forward : before.flags.direction=false) (ds : before.segments .ds=0x7c0) (es : before.segments .es=0x7c0)
    (sourceEnd : scratch+length+1<65536) (destinationEnd : finish+length+1<32768) :
    CodeBytesLoaded image (internCopy before) ∧ RuntimePatchesLoaded image (internCopy before) ∧
      PatchedRuntimeCodeLoaded image (internCopy before) := by
  have certificate := (fullCompile_loaderCertificate compiled).addresses
  have frame (offset : Nat) (bound : offset<65536) :
      (internCopy before).memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset))=
        before.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset)) := by
    have point : (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset)).toNat=
        131072+offset := by
      rw [certificate.executionSegment,fullCode_physical bound]
      simp only [BitVec.toNat_ofNat]
      omega
    exact intern_copy_heap_byte source destination count forward ds es sourceEnd destinationEnd (by rw [point];omega)
  refine ⟨?_,?_,?_⟩
  · intro i byte member
    have index : i<image.code.length := (List.getElem?_eq_some_iff.mp member).1
    have bound : image.layout.codeStart+i<65536 := by have h:=certificate.codeBound;omega
    rw [frame _ bound];exact native i byte member
  · intro offset byte member
    rw [frame _ (certificate.runtimeOffsets offset byte member)];exact runtime offset byte member
  · obtain ⟨bytes,members,loaded⟩ := patched
    exact ⟨bytes,members,by intro offset bound;rw [frame _ (by omega)];exact loaded offset bound⟩

/-- Only memory matters for the independent queue/vectors/stub. A frozen
register view expresses that frame; it is not an intermediate CPU state. -/
theorem FullImageKeyboardEnvironment.intern_copy {before : State} {world : BiosWorld} {cursor : Word}
    {scratch finish length : Nat} (keyboard : FullImageKeyboardEnvironment before world cursor)
    (source : before.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 finish)
    (count : before.regs .cx=BitVec.ofNat 16 (length+1))
    (forward : before.flags.direction=false) (ds : before.segments .ds=0x7c0) (es : before.segments .es=0x7c0)
    (sourceEnd : scratch+length+1<65536) (destinationEnd : finish+length+1<32768)
    (stackSeparate : finish+length+1≤(before.regs .sp).toNat) :
    FullImageKeyboardEnvironment (internCopy before) world cursor := by
  let frozen := {before with memory := (internCopy before).memory}
  let used := (before.regs .sp).toNat-finish
  have frame : FullImageScratchFrame before frozen used := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro point outside
    apply intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    rcases outside with below | above
    · exact Or.inl (by dsimp [used] at below;omega)
    · exact Or.inr (by omega)
  have transported := keyboard.scratch_frame frame (Nat.sub_le _ _) rfl
  exact transported.memory_frame (out := internCopy before) rfl
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_copy_code
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.intern_copy
