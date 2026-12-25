import SlispCompiler.Correctness.FullImageNativeRejectOperandEvents
import SlispCompiler.Correctness.FullImageNativeSourceNearJumpBiosEvents
import SlispCompiler.Correctness.FullImageLabel5QuoteFallbackBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem NativeSourceCellRejectTailLoaded.reject_jump {image : Image} {st : ArchitecturalState} {node reject label5 : Nat}
    (loaded : NativeSourceCellRejectTailLoaded image st reject node label5) :
    NativeGcRelativeJumpLoaded image st (reject+4) label5 := by
  intro i byte selected
  have bound : i<3 := by have := (List.getElem?_eq_some_iff.mp selected).1;simpa [relativeBytes,wordBytes] using this
  have shape : (([0xe9]++relativeBytes label5 ((reject+4)+3)).map (BitVec.ofNat 8))[i]?=
      ((nativeSourceCellRejectTailBytes node label5 reject).map (BitVec.ofNat 8))[4+i]? := by
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp [nativeSourceCellRejectTailBytes,relativeBytes,wordBytes,Nat.add_assoc]
  simpa only [Nat.add_assoc] using loaded (4+i) byte (shape.symm.trans selected)

/-- Exact compiled reject MOV/POP/E9 constructs three actual event/Core/CPU/
BIOS steps. Natural prefetch supplies POP and E9 at either alignment; the
last real jump flushes the queue to the genuine label5 target. -/
theorem fullCompile_native_source_reject_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node reject limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (10000+node)=.ok reject)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 reject)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ label5,lookupLabel image.labels 5=.ok label5 ∧ ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 label5 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit (reserve+2) localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨actual,label5,actualFound,labelFound,base,window⟩ := fullCompile_nativeSourceCellRejectTailCode compiled node nodeBound
  have same : actual=reject := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have loaded := nativeSourceCellRejectTailLoaded_of_code base (by simpa [nativeSourceCellRejectTailBytes] using window) pre.nativeCode
  have bound : reject+7≤65536 := by
    have h := congrArg List.length window;simp [wordBytes,relativeBytes] at h
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  let pointer := 32768+4*node
  have low : BusAccess.lowByte (BitVec.ofNat 16 pointer)=BitVec.ofNat 8 (pointer%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.lowByte,BitVec.toNat_ofNat];omega
  have high : BusAccess.highByte (BitVec.ofNat 16 pointer)=BitVec.ofNat 8 (pointer/256%256) := by
    apply BitVec.eq_of_toNat_eq;simp only [BusAccess.highByte,BitVec.toNat_ofNat];omega
  have bytes : FullImageNativeMoveAxBytes before.bus.machine reject (BitVec.ofNat 16 pointer) := by
    unfold FullImageNativeMoveAxBytes;rw [pre.codeSegment]
    exact ⟨loaded 0 0xb8 (by simp [nativeSourceCellRejectTailBytes,wordBytes]),
      (loaded 1 (BitVec.ofNat 8 (pointer%256)) (by simp [nativeSourceCellRejectTailBytes,wordBytes,pointer])).trans low.symm,
      (loaded 2 (BitVec.ofNat 8 (pointer/256%256)) (by simp [nativeSourceCellRejectTailBytes,wordBytes,pointer])).trans high.symm⟩
  have popByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (reject+3)))=0x5e := by
    rw [pre.codeSegment];exact loaded 3 0x5e (by simp [nativeSourceCellRejectTailBytes,wordBytes])
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨moved,moveEvent,moveRun,moveCore,moveArch,moveCommon,moveData,movePrefetch,moveWords,moveQuiet⟩ :=
    fullImage_native_move_ax_execution false profiles haltProfile waitProfile pre data bytes fixed (by omega) entry quiet.queue (quiet.cursor.trans entry)
      (by intro h;cases h) platform quiet.toNativeReady
  have moveCPU : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch moved.bus.machine.arch := by
    have known := fullImage_native_move_ax_returned_cpu false profiles reject (BitVec.ofNat 16 pointer) before bytes entry
    rw [fullImage_native_move_ax_returned_arch,fullImage_native_move_ax_arch] at known
    rw [moveArch];exact known
  have moveIP : moved.bus.machine.arch.ip=BitVec.ofNat 16 (reject+3) := by rw [moveArch];change before.bus.machine.arch.ip+3=_;rw [entry];exact BitVec.ofNat_add_ofNat reject 3
  have moveMemory : moved.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [moveArch];rfl
  have moveSegments : moved.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [moveArch];rfl
  have moveSP : moved.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [moveArch];rfl
  have moveAX : moved.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := by rw [moveArch];rfl
  let queuedPop := decide (reject%2=0)
  have natural := fullImage_native_move_ax_fresh_queue before.bus.machine reject 0x5e fixed (by omega) popByte
  have popQueue : moved.bus.machine.prefetch.bytes=if queuedPop then [0x5e] else [] := by rw [movePrefetch,natural.1];simp [queuedPop]
  have popNext : moved.bus.machine.prefetch.nextOffset=moved.bus.machine.arch.ip+(if queuedPop then 1 else 0) := by
    rw [movePrefetch,natural.2,moveIP];by_cases even : reject%2=0 <;> simp [queuedPop,even,BitVec.ofNat_add_ofNat,Nat.add_assoc]
  have opcode : moved.bus.machine.arch.memory (SectorLisp.X86.physical (moved.bus.machine.arch.segments .cs) moved.bus.machine.arch.ip)=0x5e := by rw [moveMemory,moveSegments,moveIP];exact popByte
  have ready : FullImageNativeEventReady moved moved := {moveQuiet with inputs:=rfl}
  obtain ⟨popEvent,popRun,popCPU,popCore,popBios,popArch,popCommon,popData,popQuiet,popBytes,popCursor⟩ :=
    fullImage_native_pop_si_execution queuedPop world profiles haltProfile waitProfile moveCommon moveData (by rw [moveSP];exact upper) opcode popQueue popNext platform ready
  let popped := fullImageNativePopSiReturned queuedPop profiles moved
  have popIP : popped.bus.machine.arch.ip=BitVec.ofNat 16 (reject+4) := by rw [popArch];change moved.bus.machine.arch.ip+1=_;rw [moveIP];exact BitVec.ofNat_add_ofNat (reject+3) 1
  have popSP : popped.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [popArch];change moved.bus.machine.arch.regs .sp+2=_;rw [moveSP]
  have popAX : popped.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := by rw [popArch];exact moveAX
  have popSI : popped.bus.machine.arch.regs .si=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [popArch];change SectorLisp.X86.loadWord moved.bus.machine.arch .ss (moved.bus.machine.arch.regs .sp)=_;rw [moveSP];exact moveWords _
  have popMemory : popped.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [popArch];exact moveMemory
  let queuedJump := decide (reject%2=1)
  have fixedMove : moved.bus.machine.arch.segments .cs=0x2000 := moveCommon.codeSegment.trans (by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl)
  have jumpQueue : popped.bus.machine.prefetch.bytes=if queuedJump then [0xe9] else [] := by
    rw [popBytes];by_cases even : reject%2=0
    · simp [queuedPop,queuedJump,even,show reject%2≠1 by omega]
    · have odd : reject%2=1 := by omega
      have nextIP : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (reject+3) := by rw [movePrefetch,natural.2];simp [even]
      have aligned : (PrefetchBus.target moved.bus.machine).aligned=true := by
        rw [PrefetchBus.target,nextIP]
        change fullImageGcGuardCodeAligned moved.bus.machine (BitVec.ofNat 16 (reject+3))=true
        rw [fullImageCode_alignment moved.bus.machine (reject+3) fixedMove (by omega)];simp [Nat.add_mod,odd]
      have highByte : BusAccess.highByte (fullImageRetCodeWord moved.bus.machine)=0xe9 := by
        rw [fullImageRetCodeWord,fullImageRetCodeAddress,nextIP]
        have byte := (fullImageCode_word_bytes moved.bus.machine (reject+3) fixedMove (by omega)).2
        rw [moveMemory,moveSegments,pre.codeSegment] at byte
        exact byte.trans (by simpa [Nat.add_assoc] using loaded 4 0xe9 (by simp [nativeSourceCellRejectTailBytes,wordBytes]))
      simp [queuedPop,queuedJump,odd,even,fullImageRetFreshConsumed,aligned,highByte]
  have jumpNext : popped.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (reject+4+(if queuedJump then 1 else 0)) := by
    rw [popCursor];by_cases even : reject%2=0
    · simp [queuedPop,queuedJump,even,show reject%2≠1 by omega,movePrefetch,natural.2]
    · have odd : reject%2=1 := by omega
      have nextIP : moved.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (reject+3) := by rw [movePrefetch,natural.2];simp [even]
      have aligned : (PrefetchBus.target moved.bus.machine).aligned=true := by
        rw [PrefetchBus.target,nextIP]
        change fullImageGcGuardCodeAligned moved.bus.machine (BitVec.ofNat 16 (reject+3))=true
        rw [fullImageCode_alignment moved.bus.machine (reject+3) fixedMove (by omega)];simp [Nat.add_mod,odd]
      simp [queuedPop,queuedJump,odd,even,fullImageRetFreshConsumed,aligned,nextIP,BitVec.ofNat_add_ofNat]
  have jumpLoaded : NativeGcRelativeJumpLoaded image popped.bus.machine.arch (reject+4) label5 := by
    intro i byte selected;rw [popMemory];exact loaded.reject_jump i byte selected
  have jumpReady : FullImageNativeEventReady popped popped := {popQuiet with inputs:=rfl}
  obtain ⟨final,events,jumpRun,jumpCore,jumpIP,fresh,cursor,frame⟩ := fullImage_native_jump_event_execution queuedJump profiles haltProfile waitProfile jumpLoaded popCommon.codeSegment
    (by rw [popCommon.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl)
    (by omega) popIP jumpQueue jumpNext (by intro h;have odd := of_decide_eq_true h;simp [Nat.add_mod,odd])
    jumpReady.owner platform jumpReady.world jumpReady.running jumpReady.noReset jumpReady.previousReset jumpReady.boundary jumpReady.idle jumpReady.acknowledge jumpReady.decision jumpReady.unlocked jumpReady.noGrant jumpReady.noNmi jumpReady.noIntr jumpReady.noTrap
  have jumpCPU := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu jumpLoaded popCommon.codeSegment (by omega) popIP) jumpCore
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := .succ moveCPU (.succ popCPU jumpCPU)
  have core : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := .succ moveCore (.succ popCore jumpCore)
  have common := popCommon.readonly_register_frame frame.memory frame.segments (congrFun frame.regs .cx) (congrFun frame.regs .bp) (congrFun frame.regs .sp) (congrFun frame.regs .bx) (congrFun frame.regs .dx) (congrArg (fun f => f.direction) frame.flags)
  have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte selected;rw [frame.memory];exact popData i byte selected
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [frame.stackWord];rw [popArch];exact moveWords offset
  have jumpQuiet : FullImageGcRecursiveEventQuiet popped final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs,fresh,cursor,frame.owner.trans jumpReady.owner,frame.running,(congrArg (fun x => x.reset) frame.inputs).trans jumpReady.noReset,frame.reset.trans jumpReady.previousReset,frame.phase.trans jumpReady.boundary,frame.idle.trans jumpReady.idle,frame.ack.trans jumpReady.acknowledge,frame.unlocked,frame.nmi.trans jumpReady.noNmi,(congrArg (fun x => x.intr) frame.inputs).trans jumpReady.noIntr,(congrArg (fun f => f.trap) frame.flags).trans jumpReady.noTrap,frame.grant,frame.decision⟩
  have ready := moveQuiet.trans (popQuiet.trans jumpQuiet.toNativeReady)
  exact ⟨label5,labelFound,final,_,RunControl.steps_trans (.next moveRun (.next popRun (.refl _))) jumpRun,core,cpu,SectorLisp.X86.bios_execution_base_steps cpu world,jumpIP,
    (congrFun frame.regs .ax).trans popAX,(congrFun frame.regs .sp).trans popSP,(congrFun frame.regs .si).trans popSI,common,finalData,words,ready.fresh fresh cursor⟩
end SlispCompiler.Correctness
