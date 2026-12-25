import SlispCompiler.Correctness.FullImageGcFreshChildFrames
import SlispCompiler.Correctness.FullImageGcFreshChildCpuEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
theorem FullImageGcRecursiveFreshPre.child_cpu_event_execution_with_caller_words
    {text : String} {image : Image} {before : InputControl.State SectorLisp.X86.Memory}
    {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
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
      (RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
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
      final.bus.machine.arch = gcFresh312After (gcFresh310After (gcFresh308After before.bus.machine.arch))) ∧
      (∀ caller : SectorLisp.X86.Word, (before.bus.machine.arch.regs .sp).toNat ≤ caller.toNat →
        caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) := by
  obtain ⟨final,events,post⟩ := pre.child_cpu_event_execution profiles haltProfile waitProfile compiled
    parentBudget fresh cursor owner platform coherent running noReset previousReset boundary idle
    noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  rcases post with ⟨run,core,entry,data,bx,si,direction,budget,sp,saved,queue,cursorOut,world,inputs,ownerOut,runningOut,reset,boundaryOut,idleOut,ack,lock,nmi,trap,grant,decisionOut,arch⟩
  refine ⟨final,events,⟨run,core,entry,data,bx,si,direction,budget,sp,saved,queue,cursorOut,world,inputs,ownerOut,runningOut,reset,boundaryOut,idleOut,ack,lock,nmi,trap,grant,decisionOut,arch⟩,?_⟩
  intro caller above below
  rw [arch]
  exact pre.child_caller_word above below

end SlispCompiler.Correctness
