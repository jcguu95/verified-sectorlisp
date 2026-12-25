import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
import SlispCompiler.Correctness.FullImageNativeCallApplyChildResourceMovingKeyboardGcEntryBiosEvents
import SlispCompiler.Correctness.FullImageGcCollectionTightFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageGcReturnResources

/- Actual compiled Apply-child/GC tail restores the saved parent environment
and preserves the loaded BIOS bytes at that same source-collected endpoint.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem fullCompile_native_application_call334_child_resource_gc_moving_keyboard_return_bios_events_terminal
    (queued : Bool)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit sourceReserve spareReserve : Nat}
    {function tail values localEnvironment result : Ptr} {keyboardCursor : SectorLisp.X86.Word} {policy : AssemblyConcrete.StackPolicy}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (function,tail))
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (notQuote : (function==.atom 12)=false) (notCond : (function==.atom 18)=false)
    (child : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output
      function values localEnvironment result observations sourceReserve worldBefore worldAfter)
    (pre : FullImageCallPre image input before.bus.machine.arch limit (15906+sourceReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+52))
    (operatorWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function)
    (valuesWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr values)
    (functionBound : SectorLisp.X86.PtrInHeap input.eval.data.next function)
    (valuesBound : SectorLisp.X86.PtrInHeap input.eval.data.next values)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe8] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+52+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+52)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before)    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    {mark sourceNext : Nat} {sourceHeap : Heap} {sourceRoot : Ptr}
    (atomic : AssemblyLisp.AtomicFieldsBelow mark input.eval)
    (environmentOld : SectorLisp.X86.PtrInHeap mark localEnvironment)
    (order : mark≤input.eval.data.next) (staticBound : image.initialHeap.size≤mark)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell mark)
    (savedEnvironment : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr localEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5<32768)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect mark output.eval.data.heap output.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy output result)
    (gcCovered : 15904+policy.gcReserve output result≤15906+sourceReserve+spareReserve)
    (gcCapacity : ∀ value,Represents output.eval.data.heap result value → output.eval.data.next+value.cells<8192) :
    ∃ (gcBefore final : InputControl.State Memory) (prefixCount gcSteps : Nat) (events : List RunControl.Event) (value : Value) (finalCursor : SectorLisp.X86.Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (prefixCount+(4+gcSteps+8)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (prefixCount+(4+gcSteps+8)) before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter observations ∧
      AssemblyConcrete.Apply SectorLisp.X86.readerMachineContext ⟨0,2⟩ input function values localEnvironment output result observations ∧
      Represents output.eval.data.heap result value ∧ Represents sourceHeap sourceRoot value ∧
      SectorLisp.X86.PtrInHeap sourceNext sourceRoot ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr sourceRoot ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+6 ∧
      final.bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr localEnvironment ∧
      FullImageTerminalCallPost image (AssemblyConcrete.runtimeCollect output sourceHeap sourceNext) final.bus.machine.arch limit
        (15906+sourceReserve+spareReserve) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat+2≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ gcBefore.bus.machine.arch.ip=448 ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨gcBefore,prefixCount,prefixEvents,finalCursor,prefixRun,prefixCore,prefixBios,meaning,ip0,sp0,ax0,bound0,
    common0,gcPre,data0,stub0,words0,quiet0,keyboard0⟩ :=
    fullCompile_native_application_call334_child_resource_moving_keyboard_gc_entry_bios_events queued
      worldBefore worldAfter profiles haltProfile waitProfile compiled nodeBound original found notQuote notCond child invariant
      (Nat.le_trans staticBound order) pre stub data keyboard entry operatorWord valuesWord functionBound valuesBound queue next oddQueued platform ready
  have heapPreserved := AssemblyConcrete.apply_heap_invariant mark meaning invariant.valid
    (SectorLisp.X86.ptr_in_heap_old functionBound) (SectorLisp.X86.ptr_in_heap_old valuesBound)
    (SectorLisp.X86.ptr_in_heap_old pre.environmentBound) order atomic
  have outputInvariant : SectorLisp.X86.RuntimeRecursiveInvariant output :=
    SectorLisp.X86.runtime_recursive_invariant_transport invariant heapPreserved.1
      (AssemblyConcrete.apply_name_frame meaning).1 (AssemblyConcrete.apply_atomic_fields meaning)
  have outputAtomic := heapPreserved.2.2.2
  have outputOrder : mark≤output.eval.data.next := Nat.le_trans order heapPreserved.2.1.1
  have mark0 : SectorLisp.X86.loadWord gcBefore.bus.machine.arch .ss (gcBefore.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell mark := by
    rw [sp0];exact (words0 _ (Nat.le_refl _) pre.room.upper).trans savedMark
  have plusTwo : (before.bus.machine.arch.regs .sp+2).toNat=(before.bus.machine.arch.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide];omega
  have plusFour : (before.bus.machine.arch.regs .sp+4).toNat=(before.bus.machine.arch.regs .sp).toNat+4 := by
    simp only [BitVec.toNat_add,show (4 : Word).toNat=4 by decide];omega
  have environment0 : SectorLisp.X86.loadWord gcBefore.bus.machine.arch .ss (gcBefore.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr localEnvironment := by
    rw [sp0];exact (words0 _ (by rw [plusTwo];omega) (by rw [plusTwo];omega)).trans savedEnvironment
  obtain ⟨value,actualHeap,actualNext,actualRoot,final,gcSteps,gcEvents,gcRun,gcCore,gcCpu,gcBios,represented,profile,outValue,
    representation,rootWord,returned,dx,stack,runtime,native,patched,loaded,continuation,resumed,gcFrame,stubFinal⟩ :=
    fullCompile_gc_collection_tight_firmware_bios_events worldAfter profiles haltProfile waitProfile compiled gcPre outputInvariant outputAtomic
      gcFits gcCovered gcCapacity stub0 data0 ip0 ax0 bound0 mark0 outputOrder staticBound (by rw [sp0];omega)
      platform {quiet0 with inputs:=rfl}
  obtain ⟨heapEq,nextEq,rootEq⟩ := AssemblyLisp.car_first_heap_collect_unique profile sourceGc
  subst actualHeap;subst actualNext;subst actualRoot
  obtain ⟨valid,lower,relocatedBound,atoms⟩ := SectorLisp.X86.heap_collect_ptr_in_heap
    gcPre.representation.runtime.evaluation.heap outputInvariant.valid.ordered outputInvariant.valid.filled
    outputOrder bound0 (AssemblyLisp.car_first_heap_collect_erases profile)
  have environmentBound : SectorLisp.X86.PtrInHeap sourceNext localEnvironment :=
    SectorLisp.X86.ptrInHeap_mono lower environmentOld
  have common := fullImage_gc_return_terminal_common gcPre representation native runtime patched continuation stack
    (by rw [sp0];exact upper) (dx.trans environment0) environmentBound
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) := by
    rw [returned,sp0];exact words0 _ (by rw [plusFour];omega) (by rw [plusFour];omega)
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat+2≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (continuation.callerWords offset (by rw [sp0];exact above) bounded).trans (words0 offset (by omega) bounded)
  have bios := SectorLisp.X86.bios_execution_append prefixBios gcBios
  refine ⟨gcBefore,final,prefixCount,gcSteps,_,value,finalCursor,RunControl.steps_trans prefixRun gcRun,
    fullImageGcArchitectureCore_steps_trans prefixCore gcCore,?_,meaning,represented,outValue,relocatedBound,rootWord,caller,
    ?_,dx.trans environment0,common,loaded,callers,{resumed with inputs:=resumed.inputs.trans quiet0.inputs},ip0,stubFinal,gcFrame.keyboard_environment keyboard0 rfl⟩
  · simpa only [List.append_nil] using bios
  · rw [stack,sp0]
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_application_call334_child_resource_gc_moving_keyboard_return_bios_events_terminal
