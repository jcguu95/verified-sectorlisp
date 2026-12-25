import SlispCompiler.Correctness.FullImagePrintKeyboardRefinement
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Uniform original atom PrintObjectBudget constructs its actual caller return
and complete keyboard environment. Aided by Muse Spark and Codex. -/
theorem fullCompile_print_atom_keyboard_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {offset sourceReserve limit : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List SectorLisp.X86.TeletypeRequest} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (meaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom offset) registers out requests sourceReserve) :
    FullImagePrintObjectKeyboardRefinement image semantic (.atom offset) registers out requests sourceReserve limit
      environment profiles haltProfile waitProfile := by
  intro world before spare keyboardCursor pre data stub keyboard entry si pair platform quiet
  have bound := fullImage_print_atom_budget_offset_bound pre meaning
  have positive : decide (32768≤(SectorLisp.X86.encodePtr (.atom offset)).toNat)=false := by
    change decide (32768≤offset%65536)=false
    simp only [decide_eq_false_iff_not];omega
  have at174 : before.bus.machine.arch.ip=174 := by
    have literal : before.bus.machine.arch.ip=BitVec.ofNat 16 174 := by
      simpa only [fullImagePrintObjectBodyEntry,positive,Bool.false_eq_true,ite_false] using entry
    exact literal.trans rfl
  have actualMeaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom offset) (SectorLisp.X86.printRegistersOf before.bus.machine.arch) out requests sourceReserve := by
    rw [pair];exact meaning
  obtain ⟨count,final,events,run,core,bios,ip,sp,pairFinal,regs,segments,preFinal,dataFinal,stubFinal,words,quietFinal,keyboardFinal⟩ :=
    fullCompile_print_atom_body_keyboard_events world auxiliary testAuxiliary profiles haltProfile waitProfile
      compiled pre data stub keyboard actualMeaning (by omega) at174 si platform quiet
  exact ⟨count,final,events,run,bios,ip,sp,pairFinal,regs,preFinal,dataFinal,stubFinal,words,quietFinal,keyboardFinal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_atom_keyboard_refinement
