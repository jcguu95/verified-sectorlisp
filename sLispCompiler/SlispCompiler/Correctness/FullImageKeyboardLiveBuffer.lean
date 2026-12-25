import SlispCompiler.Correctness.FullImageGetTokenFinishReturn
import SlispCompiler.Correctness.FullImageGetTokenKeyboardDecisionRegisters
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual keyboard scratch preserves the live boot data word used by the scanner.
Aided by Muse Spark and Codex. -/
theorem FullImageKeyboardMemoryFrame.boot_data_word {before out : State} {offset : Word}
    (frame : FullImageKeyboardMemoryFrame before out) (ds : before.segments .ds = 0x7c0)
    (ss : before.segments .ss = 0x7c0) (lower : 12 ≤ (before.regs .sp).toNat)
    (bounded : offset.toNat+1 < 65536)
    (outside : offset.toNat+1 < (before.regs .sp).toNat-12 ∨ (before.regs .sp).toNat ≤ offset.toNat) :
    loadWord out .ds offset = loadWord before .ds offset := by
  simpa only [loadWord,frame.segments,ds,ss] using frame.boot_word ss lower bounded outside

/-- Initial full resources derive both boot segments and every numeric bound;
actual scratch excludes DS:FFFE. The live buffer word is not reconstructed. -/
theorem FullImageKeyboardMemoryFrame.buffer_word {image : Image} {semantic : RuntimeEvalState}
    {before out : State} {limit reserve : Nat} (frame : FullImageKeyboardMemoryFrame before out)
    (pre : FullImageExecutionPre image semantic before limit reserve) :
    loadWord out .ds 0xfffe = loadWord before .ds 0xfffe := by
  have ds := pre.representation.runtime.evaluation.heap.ds
  have ss : before.segments .ss = 0x7c0 := (pre.stackSegment.trans pre.dataSegment.symm).trans ds
  have lower : 12 ≤ (before.regs .sp).toNat := by have bound := pre.room.lower;omega
  have outside : (before.regs .sp).toNat ≤ (0xfffe : Word).toNat := by
    have upper := pre.room.upper
    have scalar : (0xfffe : Word).toNat = 65534 := by decide
    rw [scalar]
    omega
  exact frame.boot_data_word ds ss lower (by decide) (Or.inr outside)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.boot_data_word
#print axioms SlispCompiler.Correctness.FullImageKeyboardMemoryFrame.buffer_word
