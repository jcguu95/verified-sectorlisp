/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageGcHeapCollectFuelTightBiosEvents
import SlispCompiler.Correctness.FullImageGcPaddingBiosEvents
import SlispCompiler.Correctness.FullImageGcPaddingCollectionEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual padding and collection retain the same endpoint's full compiler
code/data views and caller frame. No second successful execution is supplied. -/
theorem fullCompile_gc_padding_collection_tight_frame_bios_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve mark : Nat} {root : Ptr} {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageGcPaddingPre image semantic before.bus.machine.arch limit reserve)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (live : AssemblyLisp.AtomicFieldsBelow mark semantic.eval)
    (fits : AssemblyConcrete.GcStackFits policy semantic root)
    (nativeReserve : 15904+policy.gcReserve semantic root ≤ reserve)
    (capacity : ∀ value, Represents semantic.eval.data.heap root value → semantic.eval.data.next+value.cells < 8192)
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
      SectorLisp.X86.RuntimeCore.Steps (7+(4+steps+8)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (7+(4+steps+8)) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      Represents semantic.eval.data.heap root value ∧
      AssemblyLisp.CarFirstHeapCollect mark semantic.eval.data.heap semantic.eval.data.next root outHeap outNext outRoot ∧
      Represents outHeap outRoot value ∧
      SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic outHeap outNext) final.bus.machine.arch limit ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr outRoot ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧
      CodeBytesLoaded image final.bus.machine.arch ∧
      PatchedRuntimeCodeLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨paddingEvents,paddingRun,paddingCore,paddingBios,same,paddingIp,paddingQuiet⟩ :=
    fullCompile_gc_padding7_bios_events biosWorld profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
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
  obtain ⟨outHeap,outNext,outRoot,final,steps,events,post,gcCpu,gcBios,fuelFrame⟩ :=
    fullCompile_gc_heap_collect_tight_fuel_bios_event_refinement biosWorld profiles haltProfile waitProfile compiled caller
      invariant.valid represented (capacity value represented) platform middleQuiet
  have collected := fullImageGc_fuel_runtime_spare_rep_of_resources post fuelFrame representation room invariant live (by omega)
  have returned : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) := by
    rw [post.returned];unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments,sp]
  have savedDx : final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [post.savedDx];unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments,sp]
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 := by rw [post.sp,sp]
  have continued : FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch := by
    refine ⟨post.continuation.segments.trans frame.segments,
      post.continuation.direction.trans frame.direction,
      post.continuation.bx.trans (frame.registers .bx (by decide)),
      post.continuation.bp.trans (frame.registers .bp (by decide)),?_⟩
    intro offset above below
    have preserved := post.continuation.callerWords offset (by rw [sp];exact above) below
    rw [preserved]
    unfold SectorLisp.X86.loadWord
    rw [frame.memory,frame.segments]
  have patchedFinal : PatchedRuntimeCodeLoaded image final.bus.machine.arch := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,fun offset inside => post.runtime offset (bytes offset) (members offset inside)⟩
  exact ⟨value,outHeap,outNext,outRoot,final,steps,_,RunControl.steps_trans paddingRun post.execution,
    fullImageGcArchitectureCore_steps_trans paddingCore post.trace,
    fullImageGc_silent_bios_cpu (fullImageGc_bios_silent_trans paddingBios gcBios),fullImageGc_bios_silent_trans paddingBios gcBios,represented,post.profile,post.valueRepresents,collected,
    post.rootWord,returned,savedDx,finalSp,post.runtime,post.code,patchedFinal,post.data,continued,{post.quiet with inputs := post.quiet.inputs.trans paddingQuiet.inputs}⟩


end SlispCompiler.Correctness
