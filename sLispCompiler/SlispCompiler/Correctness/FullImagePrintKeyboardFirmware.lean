import SlispCompiler.Correctness.FullImageKeyboardCallerEnvironment
import SlispCompiler.Correctness.FullImagePutCharTeletypeExecutionBios
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual PRINT INT/IRET writes preserve the complete input environment.
Aided by Muse Spark and Codex. -/
theorem fullImage_print_teletype_keyboard {before : State} {world : BiosWorld} {cursor : Word}
    (layout : InterruptLayout before) (keyboard : FullImageKeyboardEnvironment before world cursor) :
    FullImageKeyboardEnvironment (fullImageTeletypeReturned before)
      {world with teletype := world.teletype++[teletypeRequest before]} cursor := by
  exact keyboard.scratch_frame
    (fullImage_interrupt_iret_scratch_frame layout 16 2 (flags_encode_decode before.flags))
    (by have lower := layout.lower;omega) rfl

theorem fullCompile_print_teletype_keyboard {text : String} {image : Image}
    {source : AssemblyConcrete.RuntimeEvalState} {before : State} {world : BiosWorld} {cursor : Word}
    {limit reserve : Nat} (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image source before limit reserve)
    (covered : 6≤reserve) (keyboard : FullImageKeyboardEnvironment before world cursor) :
    FullImageKeyboardEnvironment (fullImageTeletypeReturned before)
      {world with teletype := world.teletype++[teletypeRequest before]} cursor := by
  have ss : before.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  exact fullImage_print_teletype_keyboard
    ⟨ss,by have lower := pre.room.lower;omega,pre.room.upper⟩ keyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_print_teletype_keyboard
#print axioms SlispCompiler.Correctness.fullCompile_print_teletype_keyboard
