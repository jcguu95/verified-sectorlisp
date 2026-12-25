import SlispCompiler.Correctness.FullImageGcFuelBiosEventInduction
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
/-- A silent BIOS execution contains CPU steps only, at the identical states. -/
theorem fullImageGc_silent_bios_cpu {count : Nat} {before final : SectorLisp.X86.State}
    {world after : SectorLisp.X86.BiosWorld}
    (run : SectorLisp.X86.BiosExecution count before final world after []) :
    SectorLisp.X86.RuntimeCore.Steps count before final := by
  generalize eq : ([] : List SectorLisp.X86.BiosEvent) = events at run
  induction run with
  | zero => exact .zero _
  | cpu step tail ih => exact .succ step (ih eq)
  | service call tail ih => cases eq
end SlispCompiler.Correctness
