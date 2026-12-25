import SlispCompiler.Correctness.FullImageEventBiosSourceExit
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Exact concrete source results project to the existing 8086 high-level Lisp
   semantics with unchanged states, pointer identities and BIOS observations.
   This is not an identification with the distinct C profile.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_event_high_level_source_exit (auxiliary : Bool) (policy : AssemblyConcrete.StackPolicy)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {sourceReserve spare : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (world : SectorLisp.X86.BiosWorld)
    (platform : environment.platform=OperandBus.ramPlatform)
    (capacity : 512+2*world.keys.length≤65534)
    (floor : 512+(15904+sourceReserve+spare+2)≤32768)
    (suffix : 4096+1+(15904+sourceReserve+spare+2)≤32768) :
    ∃ input : AssemblyConcrete.RuntimeEvalState,
      EventBiosInitialImageRep image input (loadEventBiosImage image world) world ∧
      ∀ (output : AssemblyConcrete.RuntimeEvalState) (result : Ptr) (observations : List SectorLisp.X86.BiosEvent),
        SectorLisp.X86.RuntimeEvalPaddedResourceBudget policy 4096 input image.sourceRoot image.initialEnvironment
          output result observations sourceReserve →
        ∃ final count events finalCursor,
          RunControl.Steps environment profiles haltProfile waitProfile
            (.ordinary (fullImageCanonicalEventState (loadEventBiosImage image world))) events (.ordinary final) ∧
          SectorLisp.X86.BiosExecution (3+count) (loadEventBiosImage image world) final.bus.machine.arch
            world output.eval.world observations ∧
          ExitPost image output result final.bus.machine.arch output.eval.world ∧
          AssemblyLisp.Eval (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩)
            input.eval image.sourceRoot image.initialEnvironment output.eval result observations ∧
          FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world
            finalCursor := by
  obtain ⟨input,initial,sourceExit⟩ := fullCompile_event_source_exit auxiliary policy profiles haltProfile waitProfile
    compiled world platform capacity floor suffix
  refine ⟨input,initial,?_⟩
  intro output result observations source
  obtain ⟨final,count,events,finalCursor,run,bios,post,meaning,keyboard⟩ := sourceExit output result observations source
  exact ⟨final,count,events,finalCursor,run,bios,post,
    AssemblyLisp.CarFirst.eval_erases (AssemblyConcrete.eval_projects meaning),keyboard⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_high_level_source_exit
