import SlispCompiler.Correctness.FullImageGcFreshCdrCpuCertificates
import SlispCompiler.Correctness.FullImageGcFreshPairContinuation
import SlispCompiler.Correctness.FullImageGcFreshCallEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- PUSH/MOV/CALL share one actual event witness, reach the source car's
recursive entry, and create return315 below the actual saved source cdr.
The strict-fuel stack budget transports across precisely four bytes. -/
theorem FullImageGcRecursiveFreshPre.child_cpu_event_execution
    {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {h : Heap} {mark base next a fuel : Nat} {car cdr : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageGcRecursiveFreshPre image before.bus.machine.arch h mark base next a car cdr)
    (parentBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
    (fresh : before.bus.machine.prefetch.bytes = []) (cursor : before.bus.machine.prefetch.nextOffset = 308)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEntry image final.bus.machine.arch h mark base next car 315 ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .bx = 2 ∧ final.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base ∧
      final.bus.machine.arch.flags.direction = false ∧
      FullImageGcRecursiveStackBudget fuel final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-4 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 304 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch = gcFresh312After (gcFresh310After (gcFresh308After before.bus.machine.arch)) := by
  let pushed := fullImageGcFreshPairReturned .push profiles before
  let moved := fullImageGcFreshPairReturned .mov profiles pushed
  let final := fullImageGcFreshCallReturned profiles moved
  have pushStep := fullCompile_gc_fresh_pair_event_step .push profiles haltProfile waitProfile
    compiled pre.runtimeWrites pre.codeSegment fresh cursor owner platform coherent running noReset previousReset
    boundary idle noAcknowledge decision noGrant
  have pushGrant := fullImageGc_fresh_pair_returned_noGrant .push profiles before unlocked noGrant
  have pushDecision := fullImageGc_fresh_pair_returned_decision .push profiles before noNmi noIntr noTrap
  have spNat := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2
    (by have := pre.stackFloor; omega)
  have upper : (before.bus.machine.arch.regs .sp-2).toNat+1 < 32768 := by
    change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
    rw [spNat]
    have := pre.stackUpper
    omega
  have pushMemory : pushed.bus.machine.arch.memory =
      (SectorLisp.X86.storeWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp-2)
        (fullImageGcFreshPushValue before.bus.machine.arch)).memory := rfl
  have runtimePush : RuntimePatchesLoaded image pushed.bus.machine.arch := by
    intro offset byte member
    rw [pushMemory]
    exact (pre.runtimeWrites.fullImage_stack_store compiled pre.stackSegment upper
      (value := fullImageGcFreshPushValue before.bus.machine.arch)) offset byte member
  have movStep := fullCompile_gc_fresh_pair_event_step .mov profiles haltProfile waitProfile
    compiled runtimePush pre.codeSegment rfl rfl owner platform rfl rfl noReset previousReset
    boundary idle noAcknowledge pushDecision pushGrant
  have movedGrant := fullImageGc_fresh_pair_returned_noGrant .mov profiles pushed rfl pushGrant
  have movedDecision := fullImageGc_fresh_pair_returned_decision .mov profiles pushed noNmi noIntr noTrap
  have runtimeMoved : RuntimePatchesLoaded image moved.bus.machine.arch := runtimePush
  have callStep := fullCompile_gc_fresh_call_event_step profiles haltProfile waitProfile compiled runtimeMoved
    pre.codeSegment rfl rfl owner platform rfl rfl noReset previousReset boundary idle noAcknowledge movedDecision movedGrant
  have pushCpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_fresh_push_cpu compiled pre.runtimeWrites pre.codeSegment pre.ip)
    (fullCompile_gc_fresh_pair_returned_core .push profiles before compiled pre.runtimeWrites pre.codeSegment pre.ip)
  have pushIp : pushed.bus.machine.arch.ip = 310 := by
    change before.bus.machine.arch.ip+2 = 310; rw [pre.ip]; rfl
  have movCpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_fresh_mov_cpu compiled runtimePush pre.codeSegment pushIp)
    (fullCompile_gc_fresh_pair_returned_core .mov profiles pushed compiled runtimePush pre.codeSegment pushIp)
  have movIp : moved.bus.machine.arch.ip = 312 := by
    change before.bus.machine.arch.ip+2+2 = 312; rw [pre.ip]; rfl
  have callCpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_fresh_call_cpu compiled runtimeMoved pre.codeSegment movIp)
    (fullCompile_gc_fresh_call_returned_core profiles moved compiled runtimeMoved pre.codeSegment movIp)
  have cpu : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    .succ pushCpu (.succ movCpu (.succ callCpu (.zero _)))
  have child := pre.childEntry compiled parentBudget
  have sp := (pre.steps_308_310_312_control compiled).2.2.2.2
  have saved := pre.savedCdrAtChild compiled
  have finalGrant := fullImageGcFreshCallReturned_noGrant profiles moved rfl movedGrant
  have finalDecision := fullImageGcFreshCallReturned_decision profiles moved noNmi noIntr noTrap
  refine ⟨final,_,RunControl.Steps.next pushStep (RunControl.Steps.next movStep
    (RunControl.Steps.next callStep (.refl _))),cpu,child.2.1,child.2.2.1,
    child.2.2.2.1,child.2.2.2.2.1,child.2.2.2.2.2.1,child.2.2.2.2.2.2,
    sp,saved,rfl,?_,rfl,rfl,owner,rfl,previousReset,boundary,idle,noAcknowledge,rfl,noNmi,noTrap,
    finalGrant,finalDecision,rfl⟩
  exact (fullImageGc_fresh_call_returned_entry profiles moved (by
    change before.bus.machine.arch.ip+2+2 = 312
    rw [pre.ip]; rfl)).2.1

end SlispCompiler.Correctness
