import SlispCompiler.Correctness.FullImageTerminalPaddedSourceEvalCorrectness
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Explicit idle event controller, not a successful execution certificate.
   Aided by Muse Spark and Codex. -/
def fullImageCanonicalEventState (machine : SectorLisp.X86.State) : InputControl.State Memory :=
  ⟨⟨⟨machine,.running,.minimum,⟨[],machine.ip⟩,.none,
    ⟨none,false,false⟩,⟨false,false,false⟩,false,.cpu,false⟩,
    false,none,false,false⟩,machine.memory,⟨false,false,false,true,false,false,false⟩,
    false,.boundary⟩

theorem fullImageCanonicalEventState_arch (machine : SectorLisp.X86.State) :
    (fullImageCanonicalEventState machine).bus.machine.arch=machine := rfl

theorem fullImageCanonicalEventState_quiet (machine : SectorLisp.X86.State)
    (trap : machine.flags.trap=false) :
    FullImageGcRecursiveEventQuiet (fullImageCanonicalEventState machine) (fullImageCanonicalEventState machine) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trap,?_,?_⟩
  · rfl
  · simp [fullImageCanonicalEventState,InterruptControl.chooseBoundary]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImageCanonicalEventState_arch
#print axioms SlispCompiler.Correctness.fullImageCanonicalEventState_quiet
