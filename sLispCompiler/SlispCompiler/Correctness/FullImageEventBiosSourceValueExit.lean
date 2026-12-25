import SlispCompiler.Correctness.FullImageEventBiosSourceExit
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Physical result-tree meaning reads each encoded cell from actual RAM;
   bounded atoms retain their identity. Sharing/pointer identity is additionally
   kept by the unchanged MachineHeap and ExitPost. No tree-equality claim
   replaces pointer equality. Aided by Muse Spark and Codex. -/
inductive EncodedMachineValue (machine : SectorLisp.X86.State) : Word → Value → Prop where
  | atom (symbol : Nat) : symbol < 32768 →
      EncodedMachineValue machine (BitVec.ofNat 16 symbol) (.atom symbol)
  | cons (address : Nat) {car cdr : Word} {x y : Value} : address < 8192 →
      SectorLisp.X86.loadWord machine .ds (SectorLisp.X86.encodeCell address) = car →
      SectorLisp.X86.loadWord machine .ds (SectorLisp.X86.encodeCell address+2) = cdr →
      EncodedMachineValue machine car x → EncodedMachineValue machine cdr y →
      EncodedMachineValue machine (SectorLisp.X86.encodeCell address) (.cons x y)

theorem machine_heap_represents_value {machine : SectorLisp.X86.State} {heap : Heap} {next : Nat}
    (memory : SectorLisp.X86.MachineHeap machine heap next) {pointer : Ptr} {tree : Value}
    (bound : SectorLisp.X86.PtrInHeap next pointer) (value : Represents heap pointer tree) :
    EncodedMachineValue machine (SectorLisp.X86.encodePtr pointer) tree := by
  induction value with
  | atom symbol => exact .atom symbol bound
  | @cons address car cdr x y found left right leftIH rightIH =>
    obtain ⟨carBound,cdrBound⟩ := memory.children address car cdr found
    obtain ⟨carWord,cdrWord⟩ := memory.encoded address car cdr found
    exact .cons address (by have allocated := memory.domain address car cdr found; have capacity := memory.capacity; omega)
      carWord cdrWord (leftIH carBound) (rightIH cdrBound)

theorem fullCompile_event_source_value_exit (auxiliary : Bool) (policy : AssemblyConcrete.StackPolicy)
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
        ∃ final count events finalCursor tree,
          RunControl.Steps environment profiles haltProfile waitProfile
            (.ordinary (fullImageCanonicalEventState (loadEventBiosImage image world))) events (.ordinary final) ∧
          SectorLisp.X86.BiosExecution (3+count) (loadEventBiosImage image world) final.bus.machine.arch
            world output.eval.world observations ∧
          ExitPost image output result final.bus.machine.arch output.eval.world ∧
          AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input image.sourceRoot image.initialEnvironment
            output result observations ∧
          Represents output.eval.data.heap result tree ∧
          EncodedMachineValue final.bus.machine.arch (final.bus.machine.arch.regs .ax) tree ∧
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
  have heap := AssemblyConcrete.eval_heap_invariant input.eval.data.next meaning invariant.valid
    (SectorLisp.X86.ptr_in_heap_old (by simpa only [initial.frontier] using initial.rootBound)) (SectorLisp.X86.ptr_in_heap_old (by simpa only [initial.frontier] using initial.environmentBound))
    (Nat.le_refl _) (SectorLisp.X86.runtime_rep_atomic_below initial.represented)
  obtain ⟨tree,value⟩ := heapInvariant_represents heap.1 heap.2.2.1
  have encoded := machine_heap_represents_value post.represented.evaluation.heap returned.resultBound value
  rw [←post.resultWord] at encoded
  refine ⟨final,count,prefixEvents++evalEvents,finalCursor,tree,fullRun,?_,post,meaning,value,encoded,?_⟩
  · simpa only [List.nil_append] using fullBios
  · exact finalKeyboard
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.machine_heap_represents_value
#print axioms SlispCompiler.Correctness.fullCompile_event_source_value_exit
