import SlispCompiler.Correctness.FullImageListReaderStateHeadEntrySourceEvents
import SlispCompiler.Correctness.FullImageReaderHeadTailNativeEntry
import SectorLisp.AssemblyReadHeap
import SectorLisp.AssemblyReadNames
import SectorLisp.AssemblyReadQueue
import SectorLisp.X86.TokenScanBounds
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
/- Original nonclosing ListStack scan, actual head entry, a uniform head
   induction duty, and the actual six-step tail entry share one ordinary
   execution. Source frames derive all head contract bounds. The uniform
   head duty is explicit; this does not assert completed mutual induction.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_ordinary_head_tail_entry
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source headState tailState : AssemblyReader.ReaderState}
    {result : SectorLisp.X86.TokenScanResult} {head tail : Ptr}
    {headEvents tailEvents : List SectorLisp.X86.BiosEvent} {headBudget tailBudget : Nat}
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.scanToken source.pending [] source.eval.world.keys=some result)
    (nonclosing : result.token≠[41])
    (sourceHead : AssemblyReader.ObjectStack fullImageReaderContext result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget)
    (sourceTail : AssemblyReader.ListStack fullImageReaderContext headState tailState tail tailEvents tailBudget)
    (headContract : FullImageObjectOrdinaryReturnContract image result.token
      (AssemblyReader.scanState fullImageReaderContext source result) headState head headEvents headBudget)
    (pre : FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor)
    (covered : AssemblyReader.listStackBudget headBudget tailBudget≤reserve)
    (pending : SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending)
    (found : lookupLabel image.labels 8=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+
      AssemblyReader.listStackBudget headBudget tailBudget≤(before.bus.machine.arch.regs .sp).toNat)
    (scratchRoom : 32768+4*(tailState.eval.data.next+1)+source.eval.world.keys.length+2<65534)
    (bufferRoom : 32768+4*(tailState.eval.data.next+1)+source.eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (capacity : tailState.eval.data.next+1<8192)
    (room : tailState.finish≤image.layout.symbolLimit) (within : tailState.finish≤limit)
    (fields : ∀ symbol car cdr,source.eval.atomicFields symbol=some (car,cdr) → symbol+3<source.finish)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (tailTarget : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (cursor : Word),
      lookupLabel image.labels 8=.ok tailTarget ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world headState.eval.world
        (AssemblyReader.scanEvents fullImageReaderContext source result++headEvents) ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput headState) final.bus.machine.arch limit (reserve-4) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch headState.eval.world cursor ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (tailTarget+12) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=302 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2)=SectorLisp.X86.encodePtr head ∧
      (SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc).toNat+tailBudget≤(final.bus.machine.arch.regs .sp).toNat ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=headState.pending ∧ final.bus.machine.arch.regs .bp=headState.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have budgets := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have headLocal := AssemblyReader.object_stack_local sourceHead
  change 16≤headBudget at headLocal
  have headHeap := AssemblyReader.read_object_heap_frame (AssemblyReader.object_stack_semantics sourceHead)
  have tailHeap := AssemblyReader.read_list_heap_frame (AssemblyReader.list_stack_semantics sourceTail)
  have initialHeap : source.eval.data.next≤headState.eval.data.next := headHeap.1
  have tailGrowth := tailHeap.1
  have tailNames := AssemblyReader.read_list_name_frame (AssemblyReader.list_stack_semantics sourceTail)
  have scanQueue := AssemblyReader.reader_queue_frame_scan (context:=fullImageReaderContext) observed
  have scanLength := AssemblyReader.reader_queue_length scanQueue
  have initialScratch : 32768+4*source.eval.data.next+source.eval.world.keys.length+2<65534 := by omega
  have initialBuffer : 32768+4*source.eval.data.next+source.eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat := by omega
  obtain ⟨objectTarget,objectBefore,prefixEvents,prefixCount,objectCursor,objectFound,prefixRun,prefixCore,prefixBios,
    objectPre,objectKeyboard,objectToken,objectIp,objectSp,objectSaved,objectSafe,objectDl,objectBp,objectDi,
    objectBuffer,objectBoundary,objectWords,objectQuiet⟩ :=
    fullCompile_list_reader_state_head_entry_source_events auxiliary profiles haltProfile waitProfile compiled pre keyboard
      headLocal (by omega) found entry pending (by omega) initialScratch initialBuffer observed nonclosing platform quiet
  have headScratch : 32768+4*headState.eval.data.next+
      (AssemblyReader.scanState fullImageReaderContext source result).eval.world.keys.length+2<65534 := by omega
  have headBuffer : 32768+4*headState.eval.data.next+
      (AssemblyReader.scanState fullImageReaderContext source result).eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord objectBefore.bus.machine.arch .ds 0xfffe).toNat := by rw [objectBuffer];omega
  have tokenLength := (SectorLisp.X86.scan_token_length observed).2
  simp only [List.length_nil] at tokenLength
  have consumed := (SectorLisp.X86.scan_token_consumed observed).2.1
  have tokenEnd : 32768+4*source.eval.data.next+result.token.length+1<65536 := by omega
  have headRoom : headState.finish≤image.layout.symbolLimit := Nat.le_trans tailNames.1 room
  have headWithin : headState.finish≤limit := Nat.le_trans tailNames.1 within
  have returned : FullImageReaderOrdinaryReturn image (AssemblyReader.scanState fullImageReaderContext source result)
      headState head headEvents profiles haltProfile waitProfile environment objectBefore limit (reserve-2) :=
    headContract auxiliary profiles haltProfile waitProfile objectPre objectKeyboard (by omega) objectDl
      objectFound objectIp objectToken objectDi tokenEnd objectSafe headScratch headBuffer (by omega) headRoom headWithin
      fields platform {objectQuiet with inputs:=rfl}
  obtain ⟨tailTarget,final,restEvents,restCount,cursor,tailFound,restRun,restCore,restBios,finalPre,finalKeyboard,
    finalIp,finalSp,returnSaved,headSaved,finalSafe,finalDl,finalBp,finalBoundary,finalBuffer,finalWords,finalQuiet⟩ :=
    fullImage_reader_head_tail_native_entry profiles haltProfile waitProfile compiled pre (tailBudget:=tailBudget) (by omega) objectSp objectSaved
      objectBoundary (by omega) returned platform
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (finalWords offset above bound).trans (objectWords offset above bound)
  have bios := SectorLisp.X86.bios_execution_append prefixBios restBios
  exact ⟨tailTarget,final,prefixEvents++restEvents,prefixCount+restCount,cursor,tailFound,RunControl.steps_trans prefixRun restRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalKeyboard,finalIp,finalSp,returnSaved,headSaved,finalSafe,
    finalDl,finalBp,finalBoundary,finalBuffer.trans objectBuffer,words,
    {finalQuiet with inputs:=finalQuiet.inputs.trans objectQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_ordinary_head_tail_entry
