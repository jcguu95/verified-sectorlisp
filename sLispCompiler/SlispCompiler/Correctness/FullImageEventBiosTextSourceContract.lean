import SlispCompiler.Correctness.FullImageEventBiosSourceContract
import SlispCompiler.Correctness.CompilerFullSourceDatumRepresentation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
/- The actual text pipeline determines the initial source tree of the proved
   whole-image event execution. Aided by Muse Spark and Codex. -/
def EventBiosTextSourceCorrect : Prop :=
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
      ∀ (output : AssemblyConcrete.RuntimeEvalState) (result : Ptr) (observations : List SectorLisp.X86.BiosEvent),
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
          AssemblyLisp.Eval (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩)
            input.eval image.sourceRoot image.initialEnvironment output.eval result observations ∧
          FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor


theorem eventBiosTextSourceCorrect : EventBiosTextSourceCorrect := by
  intro auxiliary profiles haltProfile waitProfile text image environment compiled world platform domain
  obtain ⟨datum,source,value⟩ := fullCompile_text_datum_representation compiled
  obtain ⟨input,initial,run⟩ := eventBiosSourceCorrect auxiliary profiles haltProfile waitProfile compiled world platform domain
  have inputValue : Represents input.eval.data.heap image.sourceRoot (compilerDatumValue datum) := by
    rw [initial.heap]
    exact value
  exact ⟨datum,input,source,inputValue,initial,run⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.eventBiosTextSourceCorrect
