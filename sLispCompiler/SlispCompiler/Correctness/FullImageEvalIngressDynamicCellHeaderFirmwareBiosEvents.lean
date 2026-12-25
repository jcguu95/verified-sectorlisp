import SlispCompiler.Correctness.FullImageEvalCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressCellHeaderEvents
import SlispCompiler.Correctness.FullImageEvalIngressLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalCellHeaderLiveEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame

/- Actual dynamic ingress/dispatch/header firmware, with unchanged complete RAM. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_eval_ingress_dynamic_cell_header_firmware_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve address : Nat} {localEnvironment function arguments : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (boundary : FullImageStackBoundary before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (function,arguments))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (dynamic : image.initialHeap.size≤address) (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+10) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+10) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      final.bus.machine.arch.ip=422 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next function ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next arguments ∧
      final.bus.machine.arch.flags.zero=((SectorLisp.X86.encodePtr function-BitVec.ofNat 16 12)==0) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      FullImageStackBoundary final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
  obtain ⟨start,dispatchBefore,headEvents,found,headRun,headCore,headBios,headCommon,headIP,headRegs,headSegments,headMemory,headWords,headQuiet⟩ :=
    fullCompile_eval_ingress_guard_live_bios_events ingress biosWorld profiles haltProfile waitProfile compiled pre boundary entry nativeReserve platform quiet
  have dispatchWord : dispatchBefore.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) := (congrFun headRegs .ax).trans expressionWord
  have miss := fullCompile_native_dynamic_cell_dispatch_miss compiled dynamic bounded
  have next : dispatchBefore.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start := headQuiet.cursor.trans headIP
  have dispatchReady : FullImageNativeEventReady dispatchBefore dispatchBefore := {headQuiet.toNativeReady with inputs:=rfl}
  obtain ⟨middle,dispatchCount,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchObserved,dispatchIP,common,regs,segments,memory,words,dispatchQuiet⟩ :=
    fullCompile_native_dispatch_miss_runtime_live_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled headCommon found headIP
      headQuiet.queue next (by rw [dispatchWord];exact miss) platform dispatchReady
  have high : 32768≤(dispatchBefore.bus.machine.arch.regs .ax).toNat := by
    rw [dispatchWord];simp only [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat];omega
  have nonzero : dispatchBefore.bus.machine.arch.regs .ax≠BitVec.ofNat 16 0 := by
    intro same;have zero := congrArg BitVec.toNat same;simp only [BitVec.toNat_ofNat] at zero;omega
  simp only [nonzero,high,ite_false,ite_true] at dispatchCore dispatchBios dispatchIP
  have middleWord : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) := (congrFun regs .ax).trans dispatchWord
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {dispatchQuiet with inputs:=rfl}
  have middleMemory : middle.bus.machine.arch.memory=before.bus.machine.arch.memory := memory.trans headMemory
  have middleStub := stub.memory_frame middleMemory
  have middleData : DataBytesLoaded image middle.bus.machine.arch := by
    intro i byte found;rw [middleMemory];exact data i byte found
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,arch,post,finalCommon,finalData,finalStub,sp,finalMemory,finalWords,tailQuiet⟩ :=
    fullCompile_eval_cell_header_firmware_bios_events biosWorld profiles haltProfile waitProfile compiled common middleStub middleData
      dispatchIP cell middleWord platform fresh
  have core := fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headCore dispatchCore) tailCore
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headBios dispatchBios) tailBios
  have count : (ingress.guardCount+(dispatchCount+6))+4=ingress.guardCount+dispatchCount+10 := by omega
  rw [count] at core bios
  have ready := (headQuiet.toNativeReady.trans dispatchQuiet.toNativeReady).trans tailQuiet.toNativeReady
  have allWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (finalWords offset).trans ((words offset).trans (headWords offset))
  have finalBoundary := boundary.ss_words (pre.dataSegment.trans pre.stackSegment.symm)
    (finalCommon.dataSegment.trans finalCommon.stackSegment.symm) allWords
  exact ⟨final,dispatchCount,_,RunControl.steps_trans (RunControl.steps_trans headRun dispatchRun) tailRun,core,bios,
    SectorLisp.X86.bios_execution_observed bios,post.entry,post.functionWord,post.functionBound,post.argumentWord,post.argumentBound,post.quoteFlag,
    finalCommon,finalBoundary,sp.trans ((congrFun regs .sp).trans (congrFun headRegs .sp)),
    fun offset => (finalWords offset).trans ((words offset).trans (headWords offset)),ready.fresh tailQuiet.queue tailQuiet.cursor,finalData,finalStub,finalMemory.trans middleMemory⟩


end SlispCompiler.Correctness
