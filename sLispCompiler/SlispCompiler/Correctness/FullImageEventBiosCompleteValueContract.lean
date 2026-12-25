import SlispCompiler.Correctness.FullImageEventBiosCompiledLanguageContract
import SlispCompiler.Correctness.FullImageEventBiosSourceValueExit
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Complete finite-resource 8086 value/event contract for the actual compiler:
   one exact loader input and one lawful exit preserve the represented result
   tree in AX/RAM, source pointer identity, every supplied compatible language
   observation sequence and exact BIOS events. Native decoding and assembler
   relocation are unconditional consequences of successful compilation.
   No machine-success premise. Aided by Muse Spark and Codex. -/
def EventBiosCompleteValueCorrect : Prop :=
∀ (_auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory},
    Full.compile text=.ok image →
    ∀ (world : SectorLisp.X86.BiosWorld), environment.platform=OperandBus.ramPlatform →
    ∀ domain : EventBiosSourceDomain image world,
    ArchitectureDecodeStream (image.code.map BitVec.toNat) ∧
    NativeSourceApplicationRelocationProvenance image ∧
    ∃ (datum : Datum) (input : AssemblyConcrete.RuntimeEvalState),
      CompilerTextDatum text Full.initialSymbols datum ∧
      Represents input.eval.data.heap image.sourceRoot (compilerDatumValue datum) ∧
      EventBiosInitialImageRep image input (loadEventBiosImage image world) world ∧
      ∀ (output : AssemblyConcrete.RuntimeEvalState) (result : Ptr) (observations : List SectorLisp.X86.BiosEvent) (languageObservations : List Lisp.IoEvent),
        Language8086.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
          input image.sourceRoot image.initialEnvironment output result observations languageObservations →
        SectorLisp.X86.RuntimeEvalPaddedResourceBudget domain.policy 4096 input image.sourceRoot image.initialEnvironment
          output result observations domain.sourceReserve →
        ∃ final count events finalCursor tree,
          RunControl.Steps environment profiles haltProfile waitProfile
            (.ordinary (fullImageCanonicalEventState (loadEventBiosImage image world))) events (.ordinary final) ∧
          SectorLisp.X86.BiosExecution count (loadEventBiosImage image world) final.bus.machine.arch
            world output.eval.world observations ∧
          SectorLisp.X86.ArchitectureCore.Steps count (loadEventBiosImage image world) final.bus.machine.arch ∧
          SectorLisp.X86.observeBiosEvents world observations=some output.eval.world ∧
          ExitPost image output result final.bus.machine.arch output.eval.world ∧
          Language8086.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩
            input image.sourceRoot image.initialEnvironment output result observations languageObservations ∧
          AssemblyLisp.Eval (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩)
            input.eval image.sourceRoot image.initialEnvironment output.eval result observations ∧
          Represents output.eval.data.heap result tree ∧
          EncodedMachineValue final.bus.machine.arch (final.bus.machine.arch.regs .ax) tree ∧
          FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor

theorem eventBiosCompleteValueCorrect : EventBiosCompleteValueCorrect := by
  intro auxiliary profiles haltProfile waitProfile text image environment compiled world platform domain
  obtain ⟨datum,source,value⟩ := fullCompile_text_datum_representation compiled
  obtain ⟨input,initial,runs⟩ := fullCompile_event_source_value_exit auxiliary domain.policy profiles haltProfile
    waitProfile (sourceReserve := domain.sourceReserve) (spare := domain.spare) compiled world platform
    domain.keyCapacity domain.stackFloor domain.nameSuffix
  have inputValue : Represents input.eval.data.heap image.sourceRoot (compilerDatumValue datum) := by
    rw [initial.heap];exact value
  refine ⟨fullCompile_decoded_code compiled,fullCompile_nativeSourceApplicationRelocation compiled,
    datum,input,source,inputValue,initial,?_⟩
  intro output result observations languageObservations language budget
  obtain ⟨final,count,events,finalCursor,tree,run,bios,post,meaning,resultValue,encoded,keyboard⟩ :=
    runs output result observations budget
  have projected := AssemblyLisp.CarFirst.eval_erases (AssemblyConcrete.eval_projects meaning)
  exact ⟨final,3+count,events,finalCursor,tree,run,bios,SectorLisp.X86.bios_execution_steps bios,
    SectorLisp.X86.bios_execution_observed bios,post,language,projected,resultValue,encoded,keyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.eventBiosCompleteValueCorrect
