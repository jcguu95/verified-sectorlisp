import SlispCompiler.Correctness.FullImageEventNativePrologueBytes
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- An unconstrained zero instruction bound cannot witness the actual loader
   exit; it must not be used to claim whole-run resource correctness.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_entry_word_ne_exit {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) :
    BitVec.ofNat 16 image.entry≠BitVec.ofNat 16 image.exit := by
  intro equal
  have same := congrArg BitVec.toNat equal
  rw [fullCompile_exit compiled] at same
  have bound := fullCompile_event_native_prologue_bound compiled
  simp only [BitVec.toNat_ofNat] at same
  omega

theorem fullCompile_no_zero_bound_exit {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {result : Ptr} {world : BiosWorld}
    (compiled : Full.compile text=.ok image) :
    ¬ (∃ count after finalWorld,
      count≤0 ∧ SectorLisp.X86.BiosExecution count (loadBiosImage image) after world finalWorld [] ∧
      ExitPost image semantic result after finalWorld) := by
  rintro ⟨count,after,finalWorld,bound,run,post⟩
  have zero : count=0 := by omega
  subst count
  have core := bios_execution_steps run
  cases core
  exact fullCompile_entry_word_ne_exit compiled ((loadBiosImage_registers image).1.symm.trans post.instructionPointer)

theorem fullCompile_any_zero_bound_exit_impossible {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {result : Ptr} {world : BiosWorld}
    {observations : List BiosEvent} (compiled : Full.compile text=.ok image) :
    ¬ (∃ count after finalWorld,
      count≤0 ∧ SectorLisp.X86.BiosExecution count (loadBiosImage image) after world finalWorld observations ∧
      ExitPost image semantic result after finalWorld) := by
  rintro ⟨count,after,finalWorld,bound,run,post⟩
  have zero : count=0 := by omega
  subst count
  have core := bios_execution_steps run
  cases core
  exact fullCompile_entry_word_ne_exit compiled ((loadBiosImage_registers image).1.symm.trans post.instructionPointer)
theorem fullCompile_inhabited_resources_refute_old_endToEnd {text : String} {image : Image}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {world : BiosWorld} {before : State}
    (compiled : Full.compile text=.ok image) (initial : InitialImageRep image input before world)
    (resources : RunResources image reader printer input) : ¬ EndToEndCorrect := by
  intro correct
  let zeroResources : RunResources image reader printer input := {resources with instructionBound:=0}
  obtain ⟨count,after,finalWorld,bound,run,post⟩ := correct compiled initial zeroResources
  rw [initial.loaded] at run
  exact fullCompile_any_zero_bound_exit_impossible compiled ⟨count,after,finalWorld,bound,run,post⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_entry_word_ne_exit
#print axioms SlispCompiler.Correctness.fullCompile_no_zero_bound_exit
#print axioms SlispCompiler.Correctness.fullCompile_any_zero_bound_exit_impossible

#print axioms SlispCompiler.Correctness.fullCompile_inhabited_resources_refute_old_endToEnd
