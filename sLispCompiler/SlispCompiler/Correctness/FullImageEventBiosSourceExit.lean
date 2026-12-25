import SlispCompiler.Correctness.FullImageEventBiosCanonicalNativeEntry
import SlispCompiler.Correctness.FullImageEventBiosTerminalExit
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Compose exact compiler initialization, actual ordinary event prologue and
   all18 terminal source evaluation through the agreed machine exit.
   Logical Sector Lisp adequacy and whole-run cost remain separate duties.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_event_initial_symbol_limit {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : 4096≤image.layout.symbolLimit := by
  obtain ⟨prepared,table,program,writes,preparedResult,imageResult,_⟩ :=
    fullCompile_original_namespace_emission compiled
  have layout := resultSatisfies_of_eq_ok (compiler_prepare_default_layout_satisfies text Full.initialSymbols) preparedResult
  have shape := compileImage_shape imageResult
  rw [shape.1,layout]
  decide

theorem fullCompile_event_source_exit (auxiliary : Bool) (policy : AssemblyConcrete.StackPolicy)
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
          AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input image.sourceRoot image.initialEnvironment
            output result observations ∧
          FullImageKeyboardEnvironment final.bus.machine.arch output.eval.world
            finalCursor := by
  obtain ⟨input,entered,prefixEvents,initial,invariant,names,frontier,entry,prefixRun,_length,arch,prefixBios,quiet,data,keyboard⟩ :=
    fullCompile_event_canonical_native_entry compiled world profiles haltProfile waitProfile platform capacity floor suffix
  refine ⟨input,initial,?_⟩
  intro output result observations source
  have implementation := fullCompile_padded_source_eval_terminal_compiler_source_moving_keyboard_bios_events
    auxiliary profiles haltProfile waitProfile (environment:=environment) compiled (fullCompile_event_initial_symbol_limit compiled) source
    .native spare invariant frontier names
  rw [initial.externalWorld] at implementation
  have enteredQuiet : FullImageGcRecursiveEventQuiet entered entered := {quiet with inputs:=rfl}
  obtain ⟨final,count,evalEvents,finalCursor,evalRun,_core,bios,meaning,returned,finalKeyboard⟩ :=
    implementation entered 512 entry.toFullImageCallPre keyboard.stub data keyboard
      (by simpa only [FullImageEvalIngress.offset] using entry.entry) (by omega) entry.rootBound
      entry.rootWord platform enteredQuiet
  have post := fullImage_event_terminal_exit_post arch entry returned rfl
  have fullRun := RunControl.steps_trans prefixRun evalRun
  have fullBios := SectorLisp.X86.bios_execution_append prefixBios bios
  refine ⟨final,count,prefixEvents++evalEvents,finalCursor,fullRun,?_,post,meaning,?_⟩
  · simpa only [List.nil_append] using fullBios
  · exact finalKeyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_event_initial_symbol_limit
#print axioms SlispCompiler.Correctness.fullCompile_event_source_exit
