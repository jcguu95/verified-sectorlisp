import SlispCompiler.Correctness.FullImageGcPadding7Events
import SlispCompiler.Correctness.FullImageGcPaddingPre

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- GC runtime representation only needs initial runtime/stack resources;
it does not require preservation of the environment-word DX across ADD. -/
theorem fullImageGc_fuel_runtime_spare_rep_of_resources
    {image : Image} {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before final : InputControl.State Memory}
    {outHeap : Heap} {mark outNext steps limit reserve : Nat} {root outRoot : Ptr}
    {value : Value} {events : List RunControl.Event}
    (post : FullImageGcHeapCollectEventPost image environment profiles haltProfile waitProfile before final
      semantic.eval.data.heap outHeap mark semantic.eval.data.next outNext steps root outRoot value events)
    (frame : ∀ p : Address, SectorLisp.X86.CollectionOutside before.bus.machine.arch mark
      (semantic.eval.data.next+value.cells) (value.depth+1) p →
      final.bus.machine.arch.memory p = before.bus.machine.arch.memory p)
    (representation : SectorLisp.X86.RuntimeSpareRep semantic before.bus.machine.arch limit)
    (room : SectorLisp.X86.RuntimeStackRoom semantic before.bus.machine.arch limit reserve)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (live : AssemblyLisp.AtomicFieldsBelow mark semantic.eval)
    (covered : 4*(value.depth+1) ≤ reserve) :
    SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic outHeap outNext)
      final.bus.machine.arch limit := by
  have segments := post.continuation.segments
  have spacing := room.spare
  have frontier := representation.spare.ordered
  have namesFloor : semantic.finish+1 ≤ (before.bus.machine.arch.regs .sp).toNat-4*(value.depth+1) := by omega
  have spareFloor : limit+1 ≤ (before.bus.machine.arch.regs .sp).toNat-4*(value.depth+1) := by omega
  have fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol = some (car,cdr) →
      symbol+3 < semantic.finish+1 ∧ OldPtr mark car ∧ OldPtr mark cdr := by
    intro symbol car cdr found
    exact ⟨by have := invariant.fieldsBefore symbol car cdr found; omega,live symbol car cdr found⟩
  obtain ⟨tree,result,represented,copied,heapEq,nextEq,rootEq⟩ := AssemblyLisp.car_first_heap_collect_result post.profile
  have order : mark ≤ outNext := by rw [nextEq]; omega
  have evaluation := SectorLisp.X86.eval_memory_collection representation.runtime.evaluation post.machineHeap
    fields order frame segments post.continuation.bp namesFloor
  have runtime := SectorLisp.X86.runtime_collection_rep representation.runtime evaluation frame segments namesFloor
  have spare : SectorLisp.X86.ReaderSpareBytes final.bus.machine.arch semantic.finish limit := by
    apply SectorLisp.X86.reader_spare_byte_frame representation.spare segments
    intro offset above below
    simpa only [segments] using (SectorLisp.X86.gc_collection_frame_symbol_byte frame segments
      representation.runtime.evaluation.heap.ds spareFloor (by omega : offset < limit+1))
  exact ⟨runtime,spare⟩

/-- Actual440 padding, caller4, recursive GC and move8 share one legal
execution and preserve the original Lisp value/runtime. Raw caller slots
are initial resources; no expected history or collected representation is an input. -/
theorem fullCompile_gc_padding_collection_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve mark : Nat} {root : Ptr} {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageGcPaddingPre image semantic before.bus.machine.arch limit reserve)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (live : AssemblyLisp.AtomicFieldsBelow mark semantic.eval)
    (fits : AssemblyConcrete.GcStackFits policy semantic root)
    (nativeReserve : 15904+policy.gcReserve semantic root ≤ reserve)
    (capacity : ∀ value, Represents semantic.eval.data.heap root value → semantic.eval.data.next+value.cells+1 < 8192)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip = 440)
    (rootWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next root)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodeCell mark)
    (order : mark ≤ semantic.eval.data.next) (staticBound : image.initialHeap.size ≤ mark)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ value outHeap outNext outRoot final steps events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (7+(4+steps+8)) before.bus.machine.arch final.bus.machine.arch ∧
      Represents semantic.eval.data.heap root value ∧
      AssemblyLisp.CarFirstHeapCollect mark semantic.eval.data.heap semantic.eval.data.next root outHeap outNext outRoot ∧
      Represents outHeap outRoot value ∧
      SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic outHeap outNext) final.bus.machine.arch limit ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr outRoot ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨paddingEvents,paddingRun,paddingCore,same,paddingIp,paddingQuiet⟩ :=
    fullCompile_gc_padding7_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  let middle := fullImageGcPadding7Returned profiles before
  obtain ⟨representation,room,native,runtime,patched,frame⟩ :=
    fullImage_gc_padding7_resources profiles pre.representation pre.room pre.nativeCode pre.runtimeWrites pre.patchedRuntime same
  obtain ⟨gcReserve,⟨value,represented,allowance⟩,covered⟩ := fits
  have fuelReserve : 15904+4*(value.depth+1) ≤ reserve := by rw [allowance] at covered;omega
  have sp := frame.registers .sp (by decide)
  have dataMiddle : DataBytesLoaded image middle.bus.machine.arch := by intro offset byte found;rw [frame.memory];exact data offset byte found
  have rootMiddle : middle.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root := (frame.registers .ax (by decide)).trans rootWord
  have markMiddle : SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp) = SectorLisp.X86.encodeCell mark := by
    unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments,sp];exact savedMark
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have caller : FullImageGcCallerPre image middle.bus.machine.arch semantic.eval.data.heap mark semantic.eval.data.next root (value.depth+1) := by
    refine ⟨SectorLisp.X86.initial_stagedHeap representation.runtime.evaluation.heap order,runtime,native,dataMiddle,
      (congrFun frame.segments .cs).trans pre.codeSegment,paddingIp,?_,?_,rootMiddle,rootBound,markMiddle,
      (frame.registers .bx (by decide)).trans pre.bx,frame.direction.trans pre.direction,?_,?_,staticBound⟩
    · rw [frame.segments,pre.stackSegment,segment];rfl
    · rw [frame.segments,pre.extraSegment,segment];rfl
    · unfold FullImageGcRecursiveStackBudget
      have lower : 512+reserve ≤ (middle.bus.machine.arch.regs .sp).toNat := room.lower
      omega
    · rw [sp];exact upper
  have middleQuiet : FullImageGcRecursiveEventQuiet middle middle := {paddingQuiet with inputs := rfl}
  obtain ⟨outHeap,outNext,outRoot,final,steps,events,post,fuelFrame⟩ :=
    fullCompile_gc_heap_collect_fuel_event_refinement profiles haltProfile waitProfile compiled caller
      invariant.valid represented (capacity value represented) platform middleQuiet
  have collected := fullImageGc_fuel_runtime_spare_rep_of_resources post fuelFrame representation room invariant live (by omega)
  have returned : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) := by
    rw [post.returned];unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments,sp]
  have savedDx : final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [post.savedDx];unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments,sp]
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 := by rw [post.sp,sp]
  exact ⟨value,outHeap,outNext,outRoot,final,steps,_,RunControl.steps_trans paddingRun post.execution,
    fullImageGcArchitectureCore_steps_trans paddingCore post.trace,represented,post.profile,post.valueRepresents,collected,
    post.rootWord,returned,savedDx,finalSp,{post.quiet with inputs := post.quiet.inputs.trans paddingQuiet.inputs}⟩

end SlispCompiler.Correctness
