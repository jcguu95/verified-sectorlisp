import SlispCompiler.Correctness.FullImageGcEventQuiet
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- A generic proof boundary keeps a concrete retirement term opaque when
   composing the next actual instruction. Aided by Muse Spark and Codex. -/
theorem FullImageGcRecursiveEventQuiet.rebase {before final : InputControl.State Memory}
    (quiet : FullImageGcRecursiveEventQuiet before final) : FullImageGcRecursiveEventQuiet final final :=
  {quiet with inputs:=rfl}
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveEventQuiet.rebase
