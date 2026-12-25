import SlispCompiler.Correctness.FullImageEventBiosHighLevelSourceExit
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Explicit source/environment resource domain for the proved event BIOS
   profile. Its fields contain no machine endpoint, trace or cost bound.
   Aided by Muse Spark and Codex. -/
structure EventBiosSourceDomain (image : Image) (world : SectorLisp.X86.BiosWorld) where
  policy : AssemblyConcrete.StackPolicy
  sourceReserve : Nat
  spare : Nat
  keyCapacity : 512+2*world.keys.length≤65534
  stackFloor : 512+(15904+sourceReserve+spare+2)≤32768
  nameSuffix : 4096+1+(15904+sourceReserve+spare+2)≤32768

def EventBiosSourceCorrect : Prop :=
  ∀ (_auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory},
    Full.compile text=.ok image →
    ∀ (world : SectorLisp.X86.BiosWorld), environment.platform=OperandBus.ramPlatform →
    ∀ domain : EventBiosSourceDomain image world,
    ∃ input : AssemblyConcrete.RuntimeEvalState,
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

theorem eventBiosSourceCorrect : EventBiosSourceCorrect := by
  intro auxiliary profiles haltProfile waitProfile text image environment compiled world platform domain
  obtain ⟨input,initial,sourceExit⟩ := fullCompile_event_high_level_source_exit auxiliary domain.policy
    profiles haltProfile waitProfile (sourceReserve:=domain.sourceReserve) (spare:=domain.spare)
    compiled world platform domain.keyCapacity domain.stackFloor domain.nameSuffix
  refine ⟨input,initial,?_⟩
  intro output result observations source
  obtain ⟨final,count,events,finalCursor,run,bios,post,meaning,keyboard⟩ := sourceExit output result observations source
  exact ⟨final,3+count,events,finalCursor,run,bios,SectorLisp.X86.bios_execution_steps bios,
    SectorLisp.X86.bios_execution_observed bios,post,meaning,keyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.eventBiosSourceCorrect
