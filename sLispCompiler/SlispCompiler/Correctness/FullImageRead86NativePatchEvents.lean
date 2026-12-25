import SlispCompiler.Correctness.FullImageNativeJumpContinuation
import SlispCompiler.Correctness.FullImageGcPatchFreshEntry

/- Actual READ86 patch to original native label9; true RAM fetch and scheduler.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageRead86PatchDisplacement (target : Nat) : Word := BitVec.ofNat 16 (target+65536-89)

/- Actual three-byte compiler patch, original label9. -/
theorem fullCompile_read86_native_patch_bytes {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target) :
    FullImageNativeJumpBytes machine 86 (fullImageRead86PatchDisplacement target) := by
  have shape := fullCompile_runtimeBuiltShape compiled
  have member (index : Nat) (bound : index < 3) :=
    runtimeCode_selectedPatch_member (shape := shape) found bound (by omega : 86+index < 471)
      (by intro runtime index built inside; exact buildRuntime_getTokenPatch_getElem? found built (by omega))
  refine ⟨?_,?_,?_⟩
  · rw [cs]
    simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using
      runtime 86 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 86 4 target)[0]?.getD 0)) (member 0 (by decide))
  · rw [cs,fullImageRead86PatchDisplacement,fullImageWord_ofNat_lowByte]
    simpa [resolvedRuntimePatchBytes,relativeBytes,wordBytes] using
      runtime 87 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 86 4 target)[1]?.getD 0)) (member 1 (by decide))
  · rw [cs]
    simpa [BusAccess.highByte,fullImageRead86PatchDisplacement,resolvedRuntimePatchBytes,relativeBytes,wordBytes,
      fullImageByte_ofNat_mod] using
      runtime 88 (BitVec.ofNat 8 ((resolvedRuntimePatchBytes 86 4 target)[2]?.getD 0)) (member 2 (by decide))

theorem fullCompile_read86_native_patch_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target) (entry : before.bus.machine.arch.ip = 86) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageNativeJumpReturned false profiles 86 (fullImageRead86PatchDisplacement target) before).bus.machine.arch := by
  rw [fullImage_native_jump_returned_eq]
  apply patchedRuntime_selectedPatch_step
    (offset := 86) (length := 4) (label := 9)
    (shape := fullCompile_runtimeBuiltShape compiled)
    (unique := (fullCompile_loaderCertificate compiled).runtimeUnique)
    (loaded := runtime) (cs := cs) (ip := entry) (found := found)
    (lengthBound := by decide) (runtimeBound := by decide)
  intro runtime index built bound
  exact buildRuntime_getTokenPatch_getElem? found built (by omega)

/-- Actual RAM fetch and patch retirement share the standard arbitrary-word
JMP witness, with unchanged data RAM, stack words and quiet control. -/
theorem fullCompile_read86_native_patch_event_execution {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 9 = .ok target) (entry : before.bus.machine.arch.ip = 86)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 86)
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
  have bytes := fullCompile_read86_native_patch_bytes compiled runtime cs found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  let final := fullImageNativeJumpReturned false profiles 86 (fullImageRead86PatchDisplacement target) before
  have step := fullImage_native_jump_event_step false profiles haltProfile waitProfile bytes fixed (by decide)
    fresh next (by intro impossible; cases impossible) owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
  have core := fullCompile_read86_native_patch_returned_core profiles before compiled runtime cs found entry
  have ip := fullImage_native_jump_returned_ip false profiles 86 target before (by decide) entry
  obtain ⟨queueEq,cursorEq,ipEq,regsEq,segmentsEq,memoryEq,flagsEq,worldEq,inputsEq⟩ :=
    fullImageNearJump_returned_frame profiles (fullImageRead86PatchDisplacement target) before
  obtain ⟨ownerEq,runningEq,resetEq,phaseEq,idleEq,ackEq,unlockedEq,nmiEq⟩ :=
    fullImageNearJump_returned_control profiles (fullImageRead86PatchDisplacement target) before
  have frame : FullImageNativeJumpFrame before final := by
    change FullImageNativeJumpFrame before
      (fullImageNativeJumpReturned false profiles 86 (fullImageRead86PatchDisplacement target) before)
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
    change (fullImageNativeJumpReturned false profiles 86 (fullImageRead86PatchDisplacement target) before).bus.machine.prefetch.bytes = []
    rw [fullImage_native_jump_returned_eq]
    exact queueEq
  have finalCursor : final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip := by
    change (fullImageNativeJumpReturned false profiles 86 (fullImageRead86PatchDisplacement target) before).bus.machine.prefetch.nextOffset =
      (fullImageNativeJumpReturned false profiles 86 (fullImageRead86PatchDisplacement target) before).bus.machine.arch.ip
    rw [fullImage_native_jump_returned_eq]
    exact cursorEq.trans ipEq.symm
  exact ⟨final,_,step,core,ip,finalQueue,finalCursor,frame⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_read86_native_patch_bytes
#print axioms SlispCompiler.Correctness.fullCompile_read86_native_patch_returned_core
#print axioms SlispCompiler.Correctness.fullCompile_read86_native_patch_event_execution
