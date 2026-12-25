import SlispCompiler.Correctness.FullImageGcFreshCarSourceCpuEvents
import SectorLisp.X86.BiosExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullImageGc_fresh_car_source_bios_event_entry
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {src h : Heap} {mark base nextCell fuel a returnIp : Nat} {car cdr : Ptr} {result : CopyResult}
    {before : InputControl.State Memory}
    (notOld : ¬ a < mark) (source : src a = some (car,cdr))
    (copyRun : copy src mark (fuel+1) h nextCell (.cell a) = some result)
    (agree : OldAgree src h base)
    (pre : FullImageGcRecursiveEntry image before.bus.machine.arch h mark base nextCell (.cell a) returnIp)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (stackBudget : FullImageGcRecursiveStackBudget (fuel+1) before.bus.machine.arch)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ rp rq child events,
      copy src mark fuel h nextCell car = some rp ∧
      copy src mark fuel rp.heap rp.next cdr = some rq ∧
      rq.heap rq.next = none ∧ mark ≤ rq.next ∧
      result = ⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩ ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary child) ∧
      SectorLisp.X86.ArchitectureCore.Steps 11 before.bus.machine.arch child.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 11 before.bus.machine.arch child.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageGcRecursiveEntry image child.bus.machine.arch h mark base nextCell car 315 ∧
      child.bus.machine.arch.regs .bx = 2 ∧ child.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base ∧
      child.bus.machine.arch.flags.direction = false ∧ FullImageGcRecursiveStackBudget fuel child.bus.machine.arch ∧
      SectorLisp.X86.loadWord child.bus.machine.arch .ss (child.bus.machine.arch.regs .sp+2) = SectorLisp.X86.encodePtr cdr ∧
      FullImageGcFreshPrefixFrame before.bus.machine.arch child.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet child child ∧ child.inputs = before.inputs := by
  obtain ⟨rp,rq,child,events,carRun,cdrRun,freshCell,nextFresh,resultEq,run,cpu,rest⟩ :=
    fullImageGc_fresh_car_source_cpu_event_entry profiles haltProfile waitProfile compiled notOld source copyRun agree pre bx si direction stackBudget platform quiet
  exact ⟨rp,rq,child,events,carRun,cdrRun,freshCell,nextFresh,resultEq,run,
    SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu biosWorld,rest⟩
end SlispCompiler.Correctness
