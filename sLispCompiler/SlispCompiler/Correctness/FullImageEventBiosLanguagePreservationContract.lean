import SlispCompiler.Correctness.FullImageEventBiosLanguageSourceContract
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
/- Preserve every supplied source language observation sequence compatible
   with the explicit finite source resource domain, not only one existential
   decoration. No machine-success history is an input.
   Aided by Muse Spark and Codex. -/
def EventBiosLanguagePreservationCorrect : Prop :=
  ∀ (_auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory},
    Full.compile text=.ok image →
    ∀ (world : SectorLisp.X86.BiosWorld), environment.platform=OperandBus.ramPlatform →
    ∀ domain : EventBiosSourceDomain image world,
    ∃ (datum : Datum) (input : AssemblyConcrete.RuntimeEvalState),
      CompilerTextDatum text Full.initialSymbols datum ∧
      Represents input.eval.data.heap image.sourceRoot (compilerDatumValue datum) ∧
      EventBiosInitialImageRep image input (loadEventBiosImage image world) world ∧
      ∀ (output : AssemblyConcrete.RuntimeEvalState) (result : Ptr) (observations : List SectorLisp.X86.BiosEvent) (languageObservations : List Lisp.IoEvent),
        Language8086.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
          input image.sourceRoot image.initialEnvironment output result observations languageObservations →
        SectorLisp.X86.RuntimeEvalPaddedResourceBudget domain.policy 4096 input image.sourceRoot image.initialEnvironment
          output result observations domain.sourceReserve →
        ∃ final count events finalCursor,
          RunControl.Steps environment profiles haltProfile waitProfile
            (.ordinary (fullImageCanonicalEventState (loadEventBiosImage image world))) events (.ordinary final) ∧
          SectorLisp.X86.BiosExecution count (loadEventBiosImage image world) final.bus.machine.arch
            world output.eval.world observations ∧
          SectorLisp.X86.ArchitectureCore.Steps count (loadEventBiosImage image world) final.bus.machine.arch ∧
          SectorLisp.X86.observeBiosEvents world observations=some output.eval.world ∧
          ExitPost image output result final.bus.machine.arch output.eval.world ∧
          Language8086.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
            input image.sourceRoot image.initialEnvironment output result observations languageObservations ∧
          FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor




theorem eventBiosLanguagePreservationCorrect : EventBiosLanguagePreservationCorrect := by
  intro auxiliary profiles haltProfile waitProfile text image environment compiled world platform domain
  obtain ⟨datum,source,value⟩ := fullCompile_text_datum_representation compiled
  obtain ⟨input,initial,runs⟩ := fullCompile_event_source_exit auxiliary domain.policy profiles haltProfile waitProfile
    (sourceReserve:=domain.sourceReserve) (spare:=domain.spare) compiled world platform
    domain.keyCapacity domain.stackFloor domain.nameSuffix
  have inputValue : Represents input.eval.data.heap image.sourceRoot (compilerDatumValue datum) := by
    rw [initial.heap]
    exact value
  refine ⟨datum,input,source,inputValue,initial,?_⟩
  intro output result observations languageObservations language budget
  obtain ⟨final,count,events,finalCursor,run,bios,post,meaning,keyboard⟩ := runs output result observations budget
  exact ⟨final,3+count,events,finalCursor,run,bios,SectorLisp.X86.bios_execution_steps bios,
    SectorLisp.X86.bios_execution_observed bios,post,language,keyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.eventBiosLanguagePreservationCorrect
