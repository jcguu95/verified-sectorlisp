import SlispCompiler.Correctness.FullImageKeyboardQueuePrefixCpuSteps
import SectorLisp.X86.GetTokenKeyboardCall
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
/- A kernel-checked witness for the extra scratch window, not a finite test of
compiler correctness. The old ABI remains available unchanged.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardScratchBefore : State :=
  {regs:=fun reg => if reg=.sp then 8192 else 0,
   segments:=fun segment => if segment=.cs then 0x2000 else 0x7c0,
   ip:=100,flags:=⟨false,false,false,false,false,false,false,false,false⟩,
   memory:=fun _ => 0}
def fullImageKeyboardScratchPoint : Address := physical 0x7c0 (8192-8)

/-- A real first PUSH DS uses a byte below the six-byte INT save slot. The
legacy protected predicate treats that byte as immutable. -/
theorem fullImage_keyboard_scratch_old_frame_conflict :
    KeyboardBootProtected fullImageKeyboardScratchBefore fullImageKeyboardScratchPoint ∧
    (fullImageKeyboardSaveDs (interruptData fullImageKeyboardScratchBefore 0x16 2 0)).memory
      fullImageKeyboardScratchPoint ≠ fullImageKeyboardScratchBefore.memory fullImageKeyboardScratchPoint := by
  unfold KeyboardBootProtected
  decide

/-- Protect Lisp/caller bytes outside an explicitly charged interrupt plus
firmware scratch interval. Device data outside the boot window is independent. -/
def FullImageKeyboardBootProtected (before : State) (scratch : Nat) (point : Address) : Prop :=
  31744≤point.toNat ∧ point.toNat<97280 ∧
    (point.toNat<31744+(before.regs .sp).toNat-(6+scratch) ∨
      31744+(before.regs .sp).toNat≤point.toNat)

theorem fullImage_keyboard_scratch_new_frame_excludes_save :
    ¬ FullImageKeyboardBootProtected fullImageKeyboardScratchBefore 6 fullImageKeyboardScratchPoint := by
  unfold FullImageKeyboardBootProtected
  decide
end SlispCompiler.Correctness
