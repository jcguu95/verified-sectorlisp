import SlispCompiler.Correctness.FullImageEventBiosLanguagePreservationContract
import SlispCompiler.Correctness.FullCompileDecodedCode
import SlispCompiler.Correctness.FullImageNativeSourceApplicationRelocationProvenance
import SlispCompiler.Correctness.FullImageLanguageEvalErasure
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- One compiler/event contract joins the exact full-code decoder stream,
   original assembler relocation windows, actual text materialization,
   original high-level 8086 source meaning, paired language/BIOS observations,
   canonical event BIOS loader and lawful agreed-exit execution.
   Original modules are reused unchanged. Aided by Muse Spark and Codex. -/
def EventBiosCompiledLanguageCorrect : Prop :=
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
          AssemblyLisp.Eval (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩)
            input.eval image.sourceRoot image.initialEnvironment output.eval result observations ∧
          FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world finalCursor

theorem eventBiosCompiledLanguageCorrect : EventBiosCompiledLanguageCorrect := by
  intro auxiliary profiles haltProfile waitProfile text image environment compiled world platform domain
  obtain ⟨datum,input,source,value,initial,runs⟩ := eventBiosLanguagePreservationCorrect auxiliary profiles
    haltProfile waitProfile compiled world platform domain
  refine ⟨fullCompile_decoded_code compiled,fullCompile_nativeSourceApplicationRelocation compiled,
    datum,input,source,value,initial,?_⟩
  intro output result observations languageObservations language budget
  obtain ⟨final,count,events,finalCursor,run,bios,steps,observed,post,meaning,keyboard⟩ :=
    runs output result observations languageObservations language budget
  have projected := AssemblyLisp.CarFirst.eval_erases
    (AssemblyConcrete.eval_projects (Language8086.eval_language_erases meaning))
  exact ⟨final,count,events,finalCursor,run,bios,steps,observed,post,meaning,projected,keyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.eventBiosCompiledLanguageCorrect
