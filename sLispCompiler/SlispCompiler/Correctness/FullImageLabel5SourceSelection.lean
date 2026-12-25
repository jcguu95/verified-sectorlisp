import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

/-- The actual TEST selects the source word's nil/atom/cell route. All words
are covered; auxiliary AF has no effect on the chosen runtime destination. -/
theorem fullImage_label5_test_source_selection (machine : ArchitecturalState) (auxiliary : Bool) (equalTarget notSignTarget : Nat) :
    fullImageLabel5RouteTarget equalTarget notSignTarget
      (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 machine)=
        (if machine.regs .ax=BitVec.ofNat 16 0 then equalTarget else if 32768≤(machine.regs .ax).toNat then 415 else notSignTarget) ∧
    1+fullImageLabel5RouteCount (SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 machine)=
        (if machine.regs .ax=BitVec.ofNat 16 0 then 3 else if 32768≤(machine.regs .ax).toNat then 6 else 5) := by
  by_cases nil : machine.regs .ax=BitVec.ofNat 16 0 <;> by_cases negative : 32768≤(machine.regs .ax).toNat
  all_goals simp [nil,negative,fullImageLabel5RouteTarget,fullImageLabel5RouteCount,nativeLabel5TestInstruction,
    SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.wordTestData,
    SectorLisp.X86.wordLogicFlags,SectorLisp.X86.setIp,SectorLisp.X86.setFlags]

end SlispCompiler.Correctness
