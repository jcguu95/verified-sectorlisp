import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageReaderCompilerFootprintInvariant
import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageRuntimeApplyMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageGcPadding7FirmwareBiosEvents
import SlispCompiler.Correctness.FullImageGcCollectionTightFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageGcReturnResources
import SlispCompiler.Correctness.FullImageOrdinaryQuietRebase
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 6000000
/- Actual runtime435 Apply, real440 padding and tight GC compose under the
specific moving-cursor Apply334 child goal. Source semantics derives the output heap invariant;
GC restores the original saved environment even when Apply changes DX.
Aided by Muse Spark and Codex. -/
theorem fullCompile_runtime_apply_gc_moving_terminal_keyboard_representation_bios_events
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit sourceReserve spareReserve mark sourceNext : Nat}
    {function values localEnvironment result sourceRoot : Ptr} {keyboardCursor : SectorLisp.X86.Word} {sourceHeap : Heap} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (compilerNames : FullImageCompilerNameFrontier image input)
    (child : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output
      function values localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image input before.bus.machine.arch limit (15904+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (entry : before.bus.machine.arch.ip=435)
    (savedFunction : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap input.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap input.eval.data.next values)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4)=SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+7<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (atomic : AssemblyLisp.AtomicFieldsBelow mark input.eval)
    (environmentOld : SectorLisp.X86.PtrInHeap mark localEnvironment)
    (order : mark≤input.eval.data.next) (staticBound : image.initialHeap.size≤mark)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect mark output.eval.data.heap output.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy output result)
    (gcCovered : 15904+policy.gcReserve output result≤15906+sourceReserve+spareReserve)
    (gcCapacity : ∀ tree,Represents output.eval.data.heap result tree → output.eval.data.next+tree.cells<8192) :
    ∃ final applyCount gcSteps events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps ((3+applyCount)+(7+(4+gcSteps+8))) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution ((3+applyCount)+(7+(4+gcSteps+8))) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      SectorLisp.X86.PtrInHeap sourceNext sourceRoot ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr sourceRoot ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+6) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+8 ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr localEnvironment ∧
      FullImageTerminalCallPost image (AssemblyConcrete.runtimeCollect output sourceHeap sourceNext) final.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat+4≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor ∧
      FullImageCompilerNameFrontier image (AssemblyConcrete.runtimeCollect output sourceHeap sourceNext) ∧
      SectorLisp.X86.RuntimeRecursiveInvariant (AssemblyConcrete.runtimeCollect output sourceHeap sourceNext) ∧
      (∃ value,Represents output.eval.data.heap result value ∧ Represents sourceHeap sourceRoot value) := by
  obtain ⟨returned,applyCount,printEvents,finalCursor,printRun,printCore,printBios,meaning,printIP,printSP,printAX,printBound,
    printCommon,printGcPre,printData,printStub,printWords,printMark,printEnvironment,printQuiet,printKeyboard⟩ :=
    fullCompile_runtime_apply_moving_keyboard_bios_events worldBefore worldAfter profiles haltProfile waitProfile
      compiled child pre stub data keyboard entry savedFunction valuesWord functionBound valuesBound savedMark savedEnvironment (by omega)
      (Nat.le_trans staticBound order) invariant platform quiet
  have returnedNumber : (returned.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    rw [printSP];simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by rfl];omega
  have printPre : FullImageGcPaddingPre image output returned.bus.machine.arch limit (15906+sourceReserve+spareReserve) := by
    refine {printGcPre with room:=⟨?_,printGcPre.room.upper,?_,?_⟩}
    · rw [returnedNumber];have := pre.room.lower;omega
    · rw [returnedNumber];have := pre.room.spare;omega
    · intro symbol car cdr found
      rw [AssemblyConcrete.apply_atomic_fields meaning] at found
      rw [returnedNumber];have := pre.room.atomic symbol car cdr found;omega
  obtain ⟨gcBefore,paddingEvents,paddingRun,paddingCore,paddingBios,paddingIP,gcPre,gcData,gcStub,paddingFrame,paddingWords,paddingQuiet⟩ :=
    fullCompile_gc_padding7_firmware_bios_events worldAfter profiles haltProfile waitProfile compiled printPre printStub printData printIP platform printQuiet.rebase
  have paddingKeyboard := printKeyboard.memory_frame paddingFrame.memory
  have paddingSP : gcBefore.bus.machine.arch.regs .sp=returned.bus.machine.arch.regs .sp := paddingFrame.registers .sp (by decide)
  have number : (before.bus.machine.arch.regs .sp+2).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  have heapPreserved := AssemblyConcrete.apply_heap_invariant mark meaning invariant.valid
    (SectorLisp.X86.ptr_in_heap_old functionBound) (SectorLisp.X86.ptr_in_heap_old valuesBound)
    (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) order atomic
  have outputInvariant : SectorLisp.X86.RuntimeRecursiveInvariant output :=
    SectorLisp.X86.runtime_recursive_invariant_transport invariant heapPreserved.1
      (AssemblyConcrete.apply_name_frame meaning).1 (AssemblyConcrete.apply_atomic_fields meaning)
  have outputAtomic := heapPreserved.2.2.2
  have outputOrder : mark≤output.eval.data.next := Nat.le_trans order heapPreserved.2.1.1
  have mark0 : SectorLisp.X86.loadWord gcBefore.bus.machine.arch .ss (gcBefore.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell mark := by
    rw [paddingSP];exact (paddingWords _).trans printMark
  have environment0 : SectorLisp.X86.loadWord gcBefore.bus.machine.arch .ss (gcBefore.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr localEnvironment := by
    rw [paddingSP];exact (paddingWords _).trans printEnvironment
  have root0 : gcBefore.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr result := (paddingFrame.registers .ax (by decide)).trans printAX
  obtain ⟨tree,actualHeap,actualNext,actualRoot,final,gcSteps,gcEvents,gcRun,gcCore,gcCpu,gcBios,represented,profile,outValue,
    representation,rootWord,returnedIP,dx,stack,runtime,native,patched,loaded,continuation,resumed,gcFrame,stubFinal⟩ :=
    fullCompile_gc_collection_tight_firmware_bios_events worldAfter profiles haltProfile waitProfile compiled gcPre outputInvariant outputAtomic gcFits gcCovered gcCapacity
      gcStub gcData paddingIP root0 printBound mark0 outputOrder staticBound
      (by rw [paddingSP,printSP,number];omega) platform paddingQuiet.rebase
  obtain ⟨heapEq,nextEq,rootEq⟩ := AssemblyLisp.car_first_heap_collect_unique profile sourceGc
  subst actualHeap;subst actualNext;subst actualRoot
  obtain ⟨valid,lower,relocatedBound,atoms⟩ := SectorLisp.X86.heap_collect_ptr_in_heap
    gcPre.representation.runtime.evaluation.heap outputInvariant.valid.ordered outputInvariant.valid.filled
    outputOrder printBound (AssemblyLisp.car_first_heap_collect_erases profile)
  have common := fullImage_gc_return_terminal_common gcPre representation native runtime patched continuation stack
    (by rw [paddingSP,printSP,number];exact upper) (dx.trans environment0) (SectorLisp.X86.ptrInHeap_mono lower environmentOld)
  have callerOffset : gcBefore.bus.machine.arch.regs .sp+4=before.bus.machine.arch.regs .sp+6 := by
    rw [paddingSP,printSP];simp only [BitVec.add_assoc];rfl
  have six : (before.bus.machine.arch.regs .sp+6).toNat=(before.bus.machine.arch.regs .sp).toNat+6 := by
    simp only [BitVec.toNat_add,show (6 : Word).toNat=6 by decide];omega
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+6) := by
    rw [returnedIP,callerOffset];exact (paddingWords _).trans (printWords _ (by rw [six];omega) (by rw [six];omega))
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat+4≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (continuation.callerWords offset (by rw [paddingSP,printSP,number];exact above) bounded).trans ((paddingWords offset).trans (printWords offset (by omega) bounded))
  have finalSP : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+8 := by
    rw [stack,paddingSP,printSP];simp only [BitVec.add_assoc];rfl
  have bios := SectorLisp.X86.bios_execution_append printBios (SectorLisp.X86.bios_execution_append paddingBios gcBios)
  exact ⟨final,applyCount,gcSteps,_,finalCursor,RunControl.steps_trans printRun (RunControl.steps_trans paddingRun gcRun),
    fullImageGcArchitectureCore_steps_trans printCore (fullImageGcArchitectureCore_steps_trans paddingCore gcCore),
    by simpa using bios,meaning,relocatedBound,rootWord,caller,finalSP,dx.trans environment0,common,loaded,stubFinal,callers,
    {resumed with inputs:=resumed.inputs.trans (paddingQuiet.inputs.trans printQuiet.inputs)},gcFrame.keyboard_environment paddingKeyboard rfl,
    (compilerNames.apply meaning).collect,⟨valid,outputInvariant.codeLower,outputInvariant.fieldsBefore⟩,
    ⟨tree,represented,outValue⟩⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_runtime_apply_gc_moving_terminal_keyboard_representation_bios_events
