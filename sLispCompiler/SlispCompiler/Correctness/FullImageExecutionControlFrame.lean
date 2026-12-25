import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame

/- Current execution resource frames; DX may contain the actual echo value.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem FullImageExecutionPre.readonly_control {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (memory : final.memory=before.memory) (segments : final.segments=before.segments)
    (regs : final.regs=before.regs) (direction : final.flags.direction=before.flags.direction) :
    FullImageExecutionPre image semantic final limit reserve :=
  pre.readonly_register_frame memory segments (congrFun regs .cx) (congrFun regs .bp)
    (congrFun regs .sp) (congrFun regs .bx) direction

theorem FullImageExecutionPre.native_jump_frame {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before final : SectorLisp.Intel8086.InputControl.State Memory} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (frame : FullImageNativeJumpFrame before final) :
    FullImageExecutionPre image semantic final.bus.machine.arch limit reserve :=
  pre.readonly_control frame.memory frame.segments frame.regs (congrArg Flags.direction frame.flags)

end SlispCompiler.Correctness
