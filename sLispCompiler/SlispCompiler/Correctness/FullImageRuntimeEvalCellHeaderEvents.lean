import SlispCompiler.Correctness.FullImageEvalCellHeaderEvents
import SlispCompiler.Correctness.FullImageEvalEntryBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeBiosEvents
import SlispCompiler.Correctness.FullImageNativeAtomDispatchMiss

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- A valid dynamic cell lies outside every original compiler node. The real
word search miss is derived, with both pointer encoding bounds explicit. -/
theorem fullCompile_native_dynamic_cell_dispatch_miss {text : String} {image : Image} {address : Nat}
    (compiled : Full.compile text=.ok image) (dynamic : image.initialHeap.size≤address) (bounded : address<8192) :
    fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size)
      (SectorLisp.X86.encodePtr (.cell address))=none := by
  cases selected : fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size)
      (SectorLisp.X86.encodePtr (.cell address)) with
  | none => rfl
  | some node =>
      obtain ⟨member,equal⟩ := fullImage_native_word_search_found selected
      have capacity := fullCompile_initial_heap_word_capacity compiled
      have inside := List.mem_range.mp member
      have numeric := congrArg BitVec.toNat equal
      simp only [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat] at numeric
      omega

/-- Full patched Eval409 reaches the source dynamic-cell header through the
actual guard/dispatcher/label5. No search miss or successful machine history
is supplied. This is a prefix to QUOTE/COND/Apply, not their final result. -/
theorem fullCompile_runtime_eval_dynamic_cell_header_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve address : Nat} {localEnvironment function arguments : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=409)
    (nativeReserve : 15904≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (function,arguments))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (dynamic : image.initialHeap.size≤address) (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (dispatchCount+15) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (dispatchCount+15) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      final.bus.machine.arch.ip=422 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next function ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next arguments ∧
      final.bus.machine.arch.flags.zero=((SectorLisp.X86.encodePtr function-BitVec.ofNat 16 12)==0) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨start,dispatchBefore,headEvents,found,headRun,headCore,headBios,headCommon,headIP,headRegs,headSegments,headMemory,headWords,headData,headQuiet⟩ :=
    fullCompile_eval_patch_guard5_bios_events biosWorld profiles haltProfile waitProfile compiled pre entry data nativeReserve platform quiet
  have dispatchWord : dispatchBefore.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) := (congrFun headRegs .ax).trans expressionWord
  have miss := fullCompile_native_dynamic_cell_dispatch_miss compiled dynamic bounded
  have next : dispatchBefore.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start := headQuiet.cursor.trans headIP
  have dispatchReady : FullImageNativeEventReady dispatchBefore dispatchBefore := {headQuiet.toNativeReady with inputs:=rfl}
  obtain ⟨middle,dispatchCount,dispatchEvents,dispatchRun,dispatchCore,dispatchBios,dispatchObserved,dispatchIP,common,loaded,regs,segments,memory,words,dispatchQuiet⟩ :=
    fullCompile_native_dispatch_miss_runtime_bios_events biosWorld auxiliary profiles haltProfile waitProfile compiled headCommon headData found headIP
      headQuiet.queue next (by rw [dispatchWord];exact miss) platform dispatchReady
  have high : 32768≤(dispatchBefore.bus.machine.arch.regs .ax).toNat := by
    rw [dispatchWord];simp only [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat];omega
  have nonzero : dispatchBefore.bus.machine.arch.regs .ax≠BitVec.ofNat 16 0 := by
    intro same;have zero := congrArg BitVec.toNat same;simp only [BitVec.toNat_ofNat] at zero;omega
  simp only [nonzero,high,ite_false,ite_true] at dispatchCore dispatchBios dispatchIP
  have middleWord : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address) := (congrFun regs .ax).trans dispatchWord
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {dispatchQuiet with inputs:=rfl}
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,tailObserved,arch,post,finalCommon,finalData,sp,finalWords,tailQuiet⟩ :=
    fullCompile_eval_cell_header_events biosWorld profiles haltProfile waitProfile compiled common loaded dispatchIP cell middleWord platform fresh
  have core := fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headCore dispatchCore) tailCore
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headBios dispatchBios) tailBios
  have count : (5+(dispatchCount+6))+4=dispatchCount+15 := by omega
  rw [count] at core bios
  have ready := (headQuiet.toNativeReady.trans dispatchQuiet.toNativeReady).trans tailQuiet.toNativeReady
  exact ⟨final,dispatchCount,_,RunControl.steps_trans (RunControl.steps_trans headRun dispatchRun) tailRun,core,bios,
    SectorLisp.X86.bios_execution_observed bios,post.entry,post.functionWord,post.functionBound,post.argumentWord,post.argumentBound,post.quoteFlag,
    finalCommon,finalData,sp.trans ((congrFun regs .sp).trans (congrFun headRegs .sp)),
    fun offset => (finalWords offset).trans ((words offset).trans (headWords offset)),ready.fresh tailQuiet.queue tailQuiet.cursor⟩

end SlispCompiler.Correctness
