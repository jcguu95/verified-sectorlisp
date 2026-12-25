import SlispCompiler.Correctness.FullImageNativeSourceCondProvenance
import SlispCompiler.Correctness.FullImageNativeMoveDiQueue
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeSourceQuoteSourceBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Execute the actual two-instruction native COND body into Evcon.
The relocated opcode and the successor queue come from current RAM; live heap,
patched runtime and caller resources are preserved without an initial data
snapshot. Aided by Muse Spark and Codex. -/
theorem fullCompile_native_source_cond_body_live_bios_events
    (world : SectorLisp.X86.BiosWorld) (queued : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {tail localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (.atom 18,tail))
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
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeSourceQuoteMoved tail before.bus.machine.arch) 390 ∧
      final.bus.machine.arch.ip=390 ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (pointerWord tail) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨actual,destination,actualFound,base,destinationFound,window⟩ := fullCompile_nativeSourceCondBody compiled node tail nodeBound original
  have same : actual=site := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have destinationEq : destination=390 := by
    rw [fullCompile_raw_cond_label compiled] at destinationFound
    exact (Except.ok.inj destinationFound).symm
  subst destination
  have bound : site+43≤65536 := by
    have length := congrArg List.length window
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    simp [wordBytes,relativeBytes] at length
    omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (site+37)
      (([0xbf]++wordBytes (pointerWord tail))++([0xe9]++relativeBytes 390 (site+43))) :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes,relativeBytes,List.append_assoc] using window) pre.nativeCode
  have moveLiteral := literal.append_left
  have rest : NativeSourceLiteralLoaded image before.bus.machine.arch (site+40) ([0xe9]++relativeBytes 390 (site+43)) := by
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
      (BitVec.ofNat 16 ((site+37)+3)))=0xe9 := by
    rw [pre.codeSegment];simpa [Nat.add_assoc] using rest 0 0xe9 (by simp)
  have naturalMove := fullImage_native_move_di_queue queued before.bus.machine (site+37) 0xe9 fixed (by omega) oddQueued successor
  let jumpQueued : Bool := decide ((site+37)%2=0)
  have jumpQueue : moved.bus.machine.prefetch.bytes=if jumpQueued then [0xe9] else [] := by
    rw [movePrefetch,naturalMove.1];simp [jumpQueued]
  have jumpCursor : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+40+(if jumpQueued then 1 else 0)) := by
    rw [movePrefetch,naturalMove.2];simp [jumpQueued,Nat.add_assoc]
  have jumpOdd : jumpQueued=true → (site+40)%2=1 := by
    intro h;have even := of_decide_eq_true h
    have : (site+37+3)%2=1 := by omega
    simpa [Nat.add_assoc] using this
  have jumpLiteral := rest.same_memory moveMemory
  have jumpLoaded : NativeGcRelativeJumpLoaded image moved.bus.machine.arch (site+40) 390 := by
    intro i byte selected
    exact jumpLiteral i byte (by simpa [Nat.add_assoc] using selected)
  have fixedMove : moved.bus.machine.arch.segments .cs=0x2000 := by rw [moveSegments];exact fixed
  obtain ⟨final,jumpEvents,jumpRun,jumpCore,jumpArch,common,jumpWords,jumpQuiet⟩ :=
    fullImage_native_jump_live_resources jumpQueued profiles haltProfile waitProfile moveCommon jumpLoaded
      moveCommon.codeSegment fixedMove (by omega) movedIP jumpQueue jumpCursor jumpOdd platform {moveQuiet with inputs:=rfl}
  have jumpCPU := fullImageConsCpu_single_restrict
    (fullImage_native_jump_target_cpu jumpLoaded moveCommon.codeSegment (by omega) movedIP) jumpCore
  have cpu : SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ moveCPU jumpCPU
  have core : SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch := .succ moveCore jumpCore
  have finalArch : final.bus.machine.arch=SectorLisp.X86.setIp (nativeSourceQuoteMoved tail before.bus.machine.arch) 390 := by
    rw [jumpArch,movedArch];rfl
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (jumpWords offset).trans (moveWords offset)
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    {(moveQuiet.trans jumpQuiet.toNativeReady) with queue:=jumpQuiet.queue,cursor:=jumpQuiet.cursor}
  refine ⟨final,moveEvent::jumpEvents,.next moveRun jumpRun,core,cpu,
    SectorLisp.X86.bios_execution_base_steps cpu world,finalArch,?_,?_,?_,?_,common,words,quiet⟩ <;>
    rw [finalArch] <;> rfl
end SlispCompiler.Correctness
