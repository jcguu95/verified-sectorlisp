import SlispCompiler.Correctness.FullImageNativeJumpContinuation
import SlispCompiler.Correctness.FullNativeDispatchJump

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalDispatchDisplacement (image : Image) (target : Nat) : Word :=
  BitVec.ofNat 16 (target+65536-(image.entry+28))

/-- The actual native dispatch E9 comes from assembled native bytes,
not the raw409 runtime patch. The target is the selected balanced-tree root. -/
theorem fullCompile_eval_dispatch_bytes {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target) :
    FullImageNativeJumpBytes machine (image.entry+25) (fullImageEvalDispatchDisplacement image target) := by
  obtain ⟨selected,selectedFound,loaded⟩ := fullCompile_nativeDispatchJumpLoaded compiled code
  rw [found] at selectedFound
  have same : selected=target := (Except.ok.inj selectedFound).symm
  subst selected
  refine ⟨?_,?_,?_⟩
  · rw [cs]
    simpa [nativeDispatchJumpByte,nativeDispatchJumpBytes,relativeBytes,wordBytes] using loaded 0 (by decide)
  · rw [cs,fullImageEvalDispatchDisplacement,fullImageWord_ofNat_lowByte]
    simpa [nativeDispatchJumpByte,nativeDispatchJumpBytes,relativeBytes,wordBytes] using loaded 1 (by decide)
  · rw [cs]
    simpa [BusAccess.highByte,fullImageEvalDispatchDisplacement,nativeDispatchJumpByte,nativeDispatchJumpBytes,relativeBytes,wordBytes,
      fullImageByte_ofNat_mod] using loaded 2 (by decide)

theorem fullCompile_eval_dispatch_bound {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : image.entry+28≤65536 := by
  obtain ⟨target,found,code⟩ := fullCompile_dispatchJump compiled
  have length := congrArg List.length code
  simp [relativeBytes,wordBytes] at length
  have bounds := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have entryEq := (fullCompile_nativeEntry compiled).1
  omega

theorem fullCompile_eval_dispatch_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+25)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before).bus.machine.arch := by
  rw [fullImage_native_jump_returned_eq]
  obtain ⟨selected,selectedFound,loaded⟩ := fullCompile_nativeDispatchJumpLoaded compiled code
  rw [found] at selectedFound
  have same : selected=target := (Except.ok.inj selectedFound).symm
  subst selected
  exact nativeDispatchJump_step loaded cs entry

/-- Actual native RAM fetch and jump retirement share the standard arbitrary-word
JMP witness, with unchanged data RAM, stack words and quiet control. -/
theorem fullCompile_eval_dispatch_event_execution {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size)) = .ok target) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (image.entry+25))
    (queue : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (image.entry+25))
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧ final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageNativeJumpFrame before final := by
  have bytes := fullCompile_eval_dispatch_bytes compiled code cs found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  let final := fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before
  have step := fullImage_native_jump_event_step false profiles haltProfile waitProfile bytes fixed (fullCompile_eval_dispatch_bound compiled)
    queue next (by intro impossible;cases impossible) owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have core := fullCompile_eval_dispatch_returned_core profiles before compiled code cs found entry
  have ip := fullImage_native_jump_returned_ip false profiles (image.entry+25) target before (fullCompile_eval_dispatch_bound compiled) entry
  obtain ⟨queueEq,cursorEq,ipEq,regsEq,segmentsEq,memoryEq,flagsEq,worldEq,inputsEq⟩ :=
    fullImageNearJump_returned_frame profiles (fullImageEvalDispatchDisplacement image target) before
  obtain ⟨ownerEq,runningEq,resetEq,phaseEq,idleEq,ackEq,unlockedEq,nmiEq⟩ :=
    fullImageNearJump_returned_control profiles (fullImageEvalDispatchDisplacement image target) before
  have frame : FullImageNativeJumpFrame before final := by
    change FullImageNativeJumpFrame before
      (fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before)
    rw [fullImage_native_jump_returned_eq]
    exact {
      regs := regsEq,segments := segmentsEq,memory := memoryEq,flags := flagsEq,world := worldEq,inputs := inputsEq
      stackWord := fullImageNearJump_returned_stack_word profiles _ before
      returnWord := fullImageNearJump_returned_return_word profiles _ before
      owner := ownerEq,running := runningEq,reset := resetEq,phase := phaseEq,idle := idleEq
      ack := ackEq,unlocked := unlockedEq,nmi := nmiEq
      grant := fullImageNearJump_returned_noGrant profiles _ before unlocked noGrant
      decision := fullImageNearJump_returned_decision profiles _ before noNmi noIntr noTrap }
  have finalQueue : final.bus.machine.prefetch.bytes = [] := by
    change (fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before).bus.machine.prefetch.bytes = []
    rw [fullImage_native_jump_returned_eq]
    exact queueEq
  have finalCursor : final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip := by
    change (fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before).bus.machine.prefetch.nextOffset =
      (fullImageNativeJumpReturned false profiles (image.entry+25) (fullImageEvalDispatchDisplacement image target) before).bus.machine.arch.ip
    rw [fullImage_native_jump_returned_eq]
    exact cursorEq.trans ipEq.symm
  exact ⟨final,_,step,core,ip,finalQueue,finalCursor,frame⟩

end SlispCompiler.Correctness
