import SlispCompiler.Correctness.FullImageListOrdinaryHeadTailEntry
import SlispCompiler.Correctness.FullImageReaderOrdinaryTailReentry
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
/- Compose original nonclosing source scan and both uniform induction duties
   with actual head/tail native entries and returns, ending at302 with saved
   head and exact tail output/world/ledger. Uniform duties remain explicit;
   Cons allocation and the full mutual induction are not asserted here.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_ordinary_children_return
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
    (tailContract : FullImageListOrdinaryReturnContract image headState tailState tail tailEvents tailBudget)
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
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (cursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world tailState.eval.world
        (AssemblyReader.scanEvents fullImageReaderContext source result++headEvents++tailEvents) ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput tailState) final.bus.machine.arch limit (reserve-2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch tailState.eval.world cursor ∧
      final.bus.machine.arch.ip=302 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr head ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=tailState.pending ∧ final.bus.machine.arch.regs .bp=tailState.eval.cache ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have budgets := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  obtain ⟨tailTarget,tailBefore,prefixEvents,prefixCount,prefixCursor,tailFound,prefixRun,prefixCore,prefixBios,
    tailPre,tailKeyboard,tailIp,tailSp,tailSaved,headSaved,tailSafe,tailDl,tailBp,tailBoundary,tailBuffer,
    tailWords,tailQuiet⟩ :=
    fullCompile_list_ordinary_head_tail_entry auxiliary profiles haltProfile waitProfile compiled observed nonclosing sourceHead sourceTail
      headContract pre keyboard covered pending found entry safe scratchRoom bufferRoom capacity room within fields platform quiet
  have headSource := AssemblyReader.object_stack_semantics sourceHead
  have headHeap := AssemblyReader.read_object_heap_frame headSource
  have headNames := AssemblyReader.read_object_name_frame headSource
  have scanQueue := AssemblyReader.reader_queue_frame_scan (context:=fullImageReaderContext) observed
  have headQueue := AssemblyReader.reader_queue_frame_trans scanQueue (AssemblyReader.read_object_queue_frame headSource)
  have headLength := AssemblyReader.reader_queue_length headQueue
  have tailScratch : 32768+4*tailState.eval.data.next+headState.eval.world.keys.length+2<65534 := by omega
  have tailBufferRoom : 32768+4*tailState.eval.data.next+headState.eval.world.keys.length+1≤
      (SectorLisp.X86.loadWord tailBefore.bus.machine.arch .ds 0xfffe).toNat := by rw [tailBuffer];omega
  have tailFields : ∀ symbol car cdr,headState.eval.atomicFields symbol=some (car,cdr) → symbol+3<headState.finish := by
    intro symbol car cdr field
    rw [headHeap.2.2] at field
    have originalField : source.eval.atomicFields symbol=some (car,cdr) := field
    have bounded := fields symbol car cdr originalField
    have grown : source.finish≤headState.finish := headNames.1
    omega
  have returned : FullImageReaderOrdinaryReturn image headState tailState tail tailEvents profiles haltProfile waitProfile
      environment tailBefore limit (reserve-4) :=
    tailContract auxiliary profiles haltProfile waitProfile tailPre tailKeyboard (by omega) tailDl tailFound tailIp tailSafe
      tailScratch tailBufferRoom (by omega) room within tailFields platform {tailQuiet with inputs:=rfl}
  obtain ⟨final,returnEvents,returnCount,cursor,returnRun,returnCore,returnBios,finalPre,finalKeyboard,finalIp,finalSp,
    finalAx,finalHead,finalDl,finalBp,finalBoundary,finalBuffer,finalWords,finalQuiet⟩ :=
    fullImage_reader_ordinary_tail_reenter profiles haltProfile waitProfile pre (by omega) tailSp tailSaved headSaved returned
  have lower : 4≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) := by
    have tailAbove : (tailBefore.bus.machine.arch.regs .sp).toNat≤offset.toNat := by
      rw [tailSp];change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 4).toNat≤offset.toNat
      rw [SectorLisp.X86.word_decrement_toNat _ 4 lower];omega
    exact (finalWords offset tailAbove bound).trans (tailWords offset above bound)
  have bios := SectorLisp.X86.bios_execution_append prefixBios returnBios
  exact ⟨final,prefixEvents++returnEvents,prefixCount+returnCount,cursor,RunControl.steps_trans prefixRun returnRun,
    SectorLisp.X86.bios_execution_steps bios,bios,finalPre,finalKeyboard,finalIp,finalSp,finalAx,finalHead,
    finalDl,finalBp,finalBoundary.trans tailBoundary,finalBuffer.trans tailBuffer,words,
    {finalQuiet with inputs:=finalQuiet.inputs.trans tailQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_ordinary_children_return
