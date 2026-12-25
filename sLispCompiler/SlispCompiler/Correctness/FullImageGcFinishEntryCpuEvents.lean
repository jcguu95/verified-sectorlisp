import SlispCompiler.Correctness.FullImageGcFinishPopCpuEvents
import SlispCompiler.Correctness.FullImageGcFinishCallEvents
import SlispCompiler.Correctness.FullImageGcFreshChildFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual POP320/CALL321 creates the Cons call at240, restoring mapped car
from RAM and writing true return324. Parent-owned words survive the write. -/
theorem fullCompile_gc_finish_entry_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 320)
    {h : Heap} {mark base nextCell : Nat}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (floor : 16416 ≤ (before.bus.machine.arch.regs .sp).toNat)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3 < 32768)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 320)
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
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ r, final.bus.machine.arch.regs r = if r = .di then SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp) else before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 324 ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.arch.ip = 240 ∧ final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 240 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.gcFinish2 before.bus.machine.arch).memory := by
  obtain ⟨popped,popEvent,popStep,popCore,popHeap,popRuntime,popCode,popData,popDi,popAx,popSp,popSegments,
    popFlags,popMemory,popIp,popQueue,popCursor,popWorld,popInputs,popCallers,popOwner,popRunning,popReset,
    popBoundary,popIdle,popAck,popUnlocked,popNmi,popTrap,popGrant,popDecision,popEq⟩ :=
      fullCompile_gc_finish_pop_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap
        fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
        unlocked noGrant noNmi noIntr noTrap
  subst popped
  let popped := fullImageFreshPopDiReturned profiles before
  let final := fullImageGcFinishCallReturned profiles popped
  have offset : popped.bus.machine.arch.regs .sp-2 = before.bus.machine.arch.regs .sp := BitVec.add_sub_cancel _ _
  have layout : FullImageDataStackWordLayout popped.bus.machine.arch (popped.bus.machine.arch.regs .sp-2) := by
    refine ⟨heap.ds,ss,?_,?_⟩
    · rw [offset]; omega
    · rw [offset]; omega
  have layoutFloor : 4096 ≤ (popped.bus.machine.arch.regs .sp-2).toNat := by rw [offset]; omega
  have callStep := fullCompile_gc_finish_call_event_step profiles haltProfile waitProfile compiled popRuntime cs
    popQueue popCursor popOwner platform popWorld popRunning noReset popReset popBoundary popIdle popAck popDecision popGrant
  have callCore := fullCompile_gc_finish_call_returned_core profiles popped compiled popRuntime cs popIp
  have callCpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_finish_call_cpu compiled popRuntime cs popIp) callCore
  obtain ⟨finalRuntime,finalCode,finalData⟩ := fullCompile_gc_finish_call_returned_byte_views profiles popped compiled
    popRuntime popCode popData layout layoutFloor
  have actualArch : final.bus.machine.arch = SectorLisp.X86.gcFinish2 before.bus.machine.arch := rfl
  have registers (r : SectorLisp.X86.Reg) := SectorLisp.X86.gc_finish_entry_regs before.bus.machine.arch r
  have sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := offset
  have finalHeap : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell := by
    apply SectorLisp.X86.stagedHeap_frame
      (fullImageDataStack_stagedHeap_store popHeap layout (popped.bus.machine.arch.ip+3)) <;> rfl
  have callers (caller : Word) (above : (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat)
      (below : caller.toNat+1 < 32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    have frame := fullImageDataStack_upper_word layout (value := popped.bus.machine.arch.ip+3)
      (caller := caller) (by rw [offset]; omega) below
    exact frame.trans (popCallers caller)
  have landed := fullImageGc_finish_call_returned_entry profiles popped popIp
  have grant := fullImageGcFinishCallReturned_noGrant profiles popped popUnlocked popGrant
  have finalDecision := fullImageGcFinishCallReturned_decision profiles popped popNmi noIntr popTrap
  exact ⟨final,_,RunControl.Steps.next popStep (RunControl.Steps.next callStep (.refl _)),.succ popCore (.succ callCpu (.zero _)),
    finalHeap,finalRuntime,finalCode,finalData,registers,sp,rfl,rfl,landed.2.2,callers,landed.1,rfl,landed.2.1,rfl,rfl,
    owner,rfl,previousReset,boundary,idle,noAcknowledge,rfl,noNmi,noTrap,grant,finalDecision,congrArg SectorLisp.X86.State.memory actualArch⟩

end SlispCompiler.Correctness
