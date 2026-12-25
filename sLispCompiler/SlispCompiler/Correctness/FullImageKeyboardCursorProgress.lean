/- Actual private keyboard cursor is unique and advances after input.
   The fixed-cursor child interface must not be reused for READ.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageEchoQueueReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144

theorem FullImageKeyboardEnvironment.cursor_unique {st : State} {firstWorld secondWorld : BiosWorld}
    {firstCursor secondCursor : Word}
    (first : FullImageKeyboardEnvironment st firstWorld firstCursor)
    (second : FullImageKeyboardEnvironment st secondWorld secondCursor) : firstCursor=secondCursor :=
  first.queue.1.symm.trans second.queue.1

theorem fullImage_keyboard_cursor_advance_two_ne (cursor : Word) : cursor+2≠cursor := by
  intro same
  have value := congrArg BitVec.toNat same
  have bound := cursor.isLt
  simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide] at value
  omega

theorem fullImage_keyboard_advanced_environment_excludes_old_cursor
    {st : State} {world : BiosWorld} {cursor : Word}
    (advanced : FullImageKeyboardEnvironment st world (cursor+2)) :
    ¬FullImageKeyboardEnvironment st world cursor := by
  intro old
  exact fullImage_keyboard_cursor_advance_two_ne cursor (advanced.cursor_unique old)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageKeyboardEnvironment.cursor_unique
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_advance_two_ne
#print axioms SlispCompiler.Correctness.fullImage_keyboard_advanced_environment_excludes_old_cursor
