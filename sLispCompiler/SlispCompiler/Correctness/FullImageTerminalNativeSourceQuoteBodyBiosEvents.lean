import SlispCompiler.Correctness.FullImageTerminalNativeRetEvents
import SlispCompiler.Correctness.FullImageNativeMoveDiQueue
import SlispCompiler.Correctness.FullImageNativeRetLiveExecution
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageNativeRamMovQueue
import SlispCompiler.Correctness.FullImageNativeSourceQuoteSourceBios

/- The real compiler QUOTE body, current heap and actual return slot.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Three actual instruction events for the compiler's eight-byte QUOTE body.
Both real BF entry queues are supported and both successor queues are derived
from the compiler bytes in RAM. The current heap is preserved without a frozen
initial data-image assumption. -/
theorem fullCompile_native_source_quote_body_live_bios_events_terminal
    (world : SectorLisp.X86.BiosWorld) (queued : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {tail localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (.atom 12,tail))
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+37))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xbf] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+37+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+37)%2=1)
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeSourceQuoteFinal tail before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.loadWord before.bus.machine.arch .ds (BitVec.ofNat 16 (pointerWord tail)) ∧
      FullImageTerminalCallPost image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨actual,actualFound,base,window⟩ := fullCompile_nativeSourceQuoteBody compiled node tail nodeBound original
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have bound : site+45≤65536 := by
    have length := congrArg List.length window
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    simp [wordBytes] at length
    omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (site+37)
      (([0xbf]++wordBytes (pointerWord tail))++[0x8b,0x85,0,0,0xc3]) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes,List.append_assoc] using window) pre.nativeCode
  have moveLiteral := literal.append_left
  have rest : NativeSourceLiteralLoaded image before.bus.machine.arch (site+40) ([0x8b,0x85,0,0]++[0xc3]) := by
    simpa [wordBytes] using literal.append_right
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have moveBytes : FullImageNativeMoveDiBytes before.bus.machine (site+37) (BitVec.ofNat 16 (pointerWord tail)) := by
    refine ⟨?_,?_,?_⟩
    · rw [pre.codeSegment];simpa only [Nat.add_zero] using moveLiteral 0 0xbf (by simp [wordBytes])
    · rw [pre.codeSegment]
      have byte := moveLiteral 1 (BitVec.ofNat 8 ((pointerWord tail)%256)) (by simp [wordBytes])
      have low : BitVec.ofNat 8 ((pointerWord tail)%256)=BusAccess.lowByte (BitVec.ofNat 16 (pointerWord tail)) := by
        apply BitVec.eq_of_toNat_eq;simp only [BusAccess.lowByte,BitVec.toNat_ofNat];omega
      exact byte.trans low
    · rw [pre.codeSegment]
      have byte := moveLiteral 2 (BitVec.ofNat 8 ((pointerWord tail)/256%256)) (by simp [wordBytes])
      have high : BitVec.ofNat 8 ((pointerWord tail)/256%256)=BusAccess.highByte (BitVec.ofNat 16 (pointerWord tail)) := by
        apply BitVec.eq_of_toNat_eq;simp only [BusAccess.highByte,BitVec.toNat_ofNat];omega
      exact byte.trans high
  obtain ⟨moved,moveEvent,moveRun,moveCore,moveArch,moveCommon,moveMemory,moveSegments,movePrefetch,moveWords,moveQuiet⟩ :=
    fullImage_native_move_di_live_execution queued profiles haltProfile waitProfile pre moveBytes fixed (by omega)
      entry queue next oddQueued platform ready
  have movedArch : moved.bus.machine.arch=nativeSourceQuoteMoved tail before.bus.machine.arch := moveArch
  have moveCPU : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch moved.bus.machine.arch := by
    rw [movedArch];exact nativeSourceQuote_move_cpu moveLiteral pre.codeSegment entry
  have movedIP : moved.bus.machine.arch.ip=BitVec.ofNat 16 (site+40) := by
    rw [moveArch];change before.bus.machine.arch.ip+3=_;rw [entry];exact BitVec.ofNat_add_ofNat (site+37) 3
  have successor : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+37)+3)))=0x8b := by
    rw [pre.codeSegment];simpa [Nat.add_assoc] using rest 0 0x8b (by decide)
  have naturalMove := fullImage_native_move_di_queue queued before.bus.machine (site+37) 0x8b fixed (by omega) oddQueued successor
  let loadQueued : Bool := decide ((site+37)%2=0)
  have loadQueue : moved.bus.machine.prefetch.bytes=if loadQueued then [0x8b] else [] := by
    rw [movePrefetch,naturalMove.1];simp [loadQueued]
  have loadCursor : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+40+(if loadQueued then 1 else 0)) := by
    rw [movePrefetch,naturalMove.2];simp [loadQueued,Nat.add_assoc]
  have loadOdd : loadQueued=true → (site+40)%2=1 := by
    intro h;have even := of_decide_eq_true h
    have : (site+37+3)%2=1 := by omega
    simpa [Nat.add_assoc] using this
  have loadLiteral : NativeSourceLiteralLoaded image moved.bus.machine.arch (site+40) [0x8b,0x85,0,0] :=
    rest.append_left.same_memory moveMemory
  have loadBytes : FullImageNativeRamMovBytes .quoteBody moved.bus.machine (site+40) := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [moveCommon.codeSegment];simpa only [Nat.add_zero] using loadLiteral 0 0x8b (by decide)
    · rw [moveCommon.codeSegment];exact loadLiteral 1 0x85 (by decide)
    · rw [moveCommon.codeSegment];exact loadLiteral 2 0 (by decide)
    · rw [moveCommon.codeSegment];exact loadLiteral 3 0 (by decide)
  have fixedMove : moved.bus.machine.arch.segments .cs=0x2000 := by rw [moveSegments];exact fixed
  obtain ⟨loaded,loadEvent,loadRun,loadCore,loadCPU,loadArch,loadCommon,loadMemory,loadSegments,loadPrefetch,loadWords,loadQuiet⟩ :=
    fullImage_native_ram_mov_live_execution loadQueued profiles haltProfile waitProfile moveCommon loadBytes fixedMove (by omega)
      movedIP loadQueue loadCursor loadOdd platform {moveQuiet with inputs:=rfl}
  have loadedArch : loaded.bus.machine.arch=nativeSourceQuoteLoaded tail before.bus.machine.arch := by rw [loadArch,movedArch];rfl
  have loadedIP : loaded.bus.machine.arch.ip=BitVec.ofNat 16 (site+44) := by
    rw [loadArch];change moved.bus.machine.arch.ip+4=_;rw [movedIP];exact BitVec.ofNat_add_ofNat (site+40) 4
  have retBefore : NativeSourceLiteralLoaded image moved.bus.machine.arch (site+44) [0xc3] := by
    simpa [Nat.add_assoc] using rest.append_right.same_memory moveMemory
  have nextRet : moved.bus.machine.arch.memory (SectorLisp.X86.physical (moved.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((site+40)+4)))=0xc3 := by
    rw [moveCommon.codeSegment];simpa [Nat.add_assoc] using retBefore 0 0xc3 (by decide)
  have naturalLoad := fullImage_native_four_queue loadQueued moved.bus.machine (site+40) 0xc3 fixedMove (by omega) loadOdd nextRet
  let retQueued : Bool := decide ((site+40)%2=1)
  have retQueue : loaded.bus.machine.prefetch.bytes=if retQueued then [0xc3] else [] := by
    rw [loadPrefetch,naturalLoad.1];simp [retQueued]
  have retCursor : loaded.bus.machine.prefetch.nextOffset=loaded.bus.machine.arch.ip+(if retQueued then 1 else 0) := by
    rw [loadPrefetch,naturalLoad.2,loadedIP]
    by_cases odd : (site+40)%2=1
    · simp only [retQueued,odd,decide_true,ite_true]
      exact (BitVec.ofNat_add_ofNat (site+44) 1).symm
    · simp only [retQueued,odd,decide_false,ite_false,Nat.add_zero]
      have zero : (BitVec.ofNat 16 (site+44) : Word)+0=BitVec.ofNat 16 (site+44) := BitVec.add_zero _
      exact zero.symm
  have retLiteral := retBefore.same_memory loadMemory
  have retOpcode : loaded.bus.machine.arch.memory (SectorLisp.X86.physical (loaded.bus.machine.arch.segments .cs)
      loaded.bus.machine.arch.ip)=0xc3 := by
    rw [loadCommon.codeSegment,loadedIP];simpa only [Nat.add_zero] using retLiteral 0 0xc3 (by decide)
  have loadedSP : loaded.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [loadedArch];rfl
  obtain ⟨final,retEvent,retRun,retCore,retCPU,retBios,retArch,retIP,retSP,retRegisters,common,retWords,retQuiet⟩ :=
    fullImage_native_ret_terminal_execution world retQueued profiles haltProfile waitProfile loadCommon retOpcode retQueue retCursor platform {loadQuiet with inputs:=rfl}
  have finalArch : final.bus.machine.arch=nativeSourceQuoteFinal tail before.bus.machine.arch := by rw [retArch,loadedArch];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ moveCPU (.succ loadCPU (.succ retCPU (.zero _)))
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ moveCore (.succ loadCore (.succ retCore (.zero _)))
  obtain ⟨oldCPU,oldBios,ip,sp,ax,memory,segments,code,words⟩ :=
    fullCompile_native_source_quote_body_cpu_bios world compiled nodeBound original pre.nativeCode pre.codeSegment found entry
  have si : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si := by rw [finalArch];rfl
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    {(moveQuiet.trans loadQuiet).trans retQuiet.toNativeReady with
      queue:=retQuiet.queue,cursor:=retQuiet.cursor}
  refine ⟨final,[moveEvent,loadEvent,retEvent],.next moveRun (.next loadRun (.next retRun (.refl _))),core,cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,finalArch,?_,?_,si,?_,common,?_,quiet⟩
  · rw [finalArch];exact ip
  · rw [finalArch];exact sp
  · rw [finalArch];exact ax
  · intro offset;rw [finalArch];exact words offset

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_native_source_quote_body_live_bios_events_terminal
