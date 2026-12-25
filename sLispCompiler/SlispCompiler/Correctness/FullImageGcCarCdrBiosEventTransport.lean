import SlispCompiler.Correctness.FullImageGcCarCdrCpuEventTransport
import SectorLisp.X86.BiosExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem FullImageGcRecursiveEventPost.cdr_bios_event_entry
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {carBefore afterCar : InputControl.State Memory} {src h heap : Heap}
    {mark base initialNext nextCell carSteps fuel : Nat} {car carRoot cdr : Ptr}
    {carEvents : List RunControl.Event}
    (post : FullImageGcRecursiveEventPost image environment profiles haltProfile waitProfile
      carBefore afterCar src h heap mark base initialNext nextCell carSteps car carRoot carEvents)
    (handoff : FullImageGcCarCdrRawHandoff image afterCar.bus.machine.arch src heap mark base nextCell carRoot cdr)
    (budget : 16416+4*fuel+2 ≤ (afterCar.bus.machine.arch.regs .sp).toNat)
    (upper : (afterCar.bus.machine.arch.regs .sp).toNat+3 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform) :
    ∃ child events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary afterCar) events (.ordinary child) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 afterCar.bus.machine.arch child.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 afterCar.bus.machine.arch child.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageGcCdrRawTransport image afterCar.bus.machine.arch child.bus.machine.arch src heap
        mark base nextCell carRoot cdr ∧
      FullImageGcRecursiveStackBudget fuel child.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet child child ∧
      child.bus.machine.arch = SectorLisp.X86.gcCdr3 afterCar.bus.machine.arch ∧ child.inputs = afterCar.inputs := by
  obtain ⟨final,events,run,cpu,rest⟩ := post.cdr_cpu_event_entry profiles haltProfile waitProfile compiled handoff budget upper platform
  exact ⟨final,events,run,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu biosWorld,rest⟩
end SlispCompiler.Correctness
