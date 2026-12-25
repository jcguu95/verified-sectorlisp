import SlispCompiler.Correctness.FullImageGcMoveFreshCpuEvents
import SectorLisp.X86.BiosExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullCompile_gc_move8_fresh_staged_bios_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 455)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 455)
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
    (noNmi : before.bus.machine.pending.nmi = false)
    (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    (forward : before.bus.machine.arch.flags.direction = false)
    {h : Heap} {mark base count : Nat}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base (base+count))
    (closed : OldClosed h mark)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (es : before.bus.machine.arch.segments .es = 0x7c0)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (dx : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (stack : (before.bus.machine.arch.regs .sp).toNat + 3 < 32768)
    (initialBound : image.initialHeap.size ≤ mark) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 8 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 8 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before.bus.machine.arch) ∧
      SectorLisp.X86.MachineHeap final.bus.machine.arch (C.compactHeap h mark base count) (mark+count) ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+4 ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageGcMoveEventFrame before.bus.machine.arch final.bus.machine.arch mark count := by
  obtain ⟨final,events,run,cpu,arch,rest⟩ := fullCompile_gc_move8_fresh_staged_cpu_event_refinement profiles haltProfile waitProfile compiled runtime cs entry
    fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
    forward heap closed code data es ss si dx stack initialBound
  exact ⟨final,events,run,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,cpu,
    SectorLisp.X86.bios_execution_base_steps cpu biosWorld,arch,rest⟩
end SlispCompiler.Correctness
