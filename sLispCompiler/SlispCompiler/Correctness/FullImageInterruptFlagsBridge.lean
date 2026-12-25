import SlispCompiler.Correctness.FullImageInterruptEntryTrace
import SectorLisp.Intel8086.FlagsImageCorrect

/- The event and architectural flag decoders have the same nine defined bits.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

theorem fullImage_interrupt_flags_decode (image : Word) :
    FlagsImage.decode image=SectorLisp.X86.flagsOfWord image := by
  have equality (n : Nat) : decide (n=1)=(n==1) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [equality,FlagsImage.decode,SectorLisp.X86.flagsOfWord,SectorLisp.X86.flagBit,BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]

theorem fullImage_interrupt_flags_valid (flags : Flags) (image : Word) :
    FlagsImage.Encodes flags image ↔ SectorLisp.X86.FlagsImage flags image := by
  unfold FlagsImage.Encodes SectorLisp.X86.FlagsImage
  rw [fullImage_interrupt_flags_decode]

theorem fullImage_interrupt_flags_canonical (flags : Flags) :
    FlagsImage.Encodes flags (SectorLisp.X86.encodeFlags flags) := by
  rw [fullImage_interrupt_flags_valid]
  exact SectorLisp.X86.flags_encode_decode flags

end SlispCompiler.Correctness
