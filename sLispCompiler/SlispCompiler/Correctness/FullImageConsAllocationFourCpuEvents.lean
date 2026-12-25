import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageConsAllocationThreeCpuEvents
import SlispCompiler.Correctness.FullImageConsAllocationJumpCpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual allocation stores and relocated JMP share one four-step event/Core witness. -/
theorem fullCompile_cons_allocation_four_cpu_event_execution {text : String} {image : Image} {target nextCell : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+24))
    (ds : before.bus.machine.arch.segments .ds = 0x7c0) (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (bx : before.bus.machine.arch.regs .bx = 2) (cx : before.bus.machine.arch.regs .cx = SectorLisp.X86.encodeCell nextCell)
    (room : nextCell+1 < 8192) (staticBound : image.initialHeap.size ≤ nextCell)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+24))
    (owner : before.bus.machine.busOwner = .cpu) (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory) (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch.memory = (SectorLisp.X86.cons3 before.bus.machine.arch).memory ∧
      final.bus.machine.arch.regs = (SectorLisp.X86.cons3 before.bus.machine.arch).regs ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageConsAllocationQuiet before final ∧
      (∀ caller : Word, caller.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.arch.ip = 246 ∧ final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 246 := by
  obtain ⟨middle,events,run,core,actual,rm,cm,dm,quiet,callers,ip,queue,cursor⟩ :=
    fullCompile_cons_allocation_three_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs found entry ds ss bx cx room staticBound
      fresh next owner platform coherent running noReset previousReset boundary idle ack decision unlocked noGrant noNmi noIntr noTrap
  have middleCs := (congrFun quiet.segments .cs).trans cs
  have odd : decide (target%2 = 1) = true → (target+30)%2 = 1 := by intro q;have p := of_decide_eq_true q;omega
  obtain ⟨final,tailEvents,tailRun,tailCore,finalIp,finalQueue,finalCursor,frame⟩ :=
    fullCompile_cons_allocation_jump_cpu_event_execution (decide (target%2 = 1)) profiles haltProfile waitProfile compiled cm middleCs found ip queue cursor odd
      quiet.owner platform quiet.world quiet.running quiet.noReset quiet.reset quiet.phase quiet.idle quiet.ack quiet.decision quiet.unlocked quiet.grant quiet.nmi quiet.intr quiet.trap
  have finalQuiet : FullImageConsAllocationQuiet before final := {
    segments := frame.segments.trans quiet.segments,flags := frame.flags.trans quiet.flags
    ax := (congrFun frame.regs .ax).trans quiet.ax,bx := (congrFun frame.regs .bx).trans quiet.bx,sp := (congrFun frame.regs .sp).trans quiet.sp
    world := frame.world.trans frame.memory.symm,inputs := frame.inputs.trans quiet.inputs
    owner := frame.owner.trans quiet.owner,running := frame.running
    noReset := (congrArg Inputs.reset frame.inputs).trans quiet.noReset,reset := frame.reset.trans quiet.reset
    phase := frame.phase.trans quiet.phase,idle := frame.idle.trans quiet.idle,ack := frame.ack.trans quiet.ack
    unlocked := frame.unlocked,nmi := frame.nmi.trans quiet.nmi,intr := (congrArg Inputs.intr frame.inputs).trans quiet.intr
    trap := (congrArg SectorLisp.X86.Flags.trap frame.flags).trans quiet.trap,grant := frame.grant,decision := frame.decision }
  have rf : RuntimePatchesLoaded image final.bus.machine.arch := by intro offset byte member;rw [frame.memory];exact rm offset byte member
  have cf : CodeBytesLoaded image final.bus.machine.arch := by intro offset byte member;rw [frame.memory];exact cm offset byte member
  have df : DataBytesLoaded image final.bus.machine.arch := by intro offset byte member;rw [frame.memory];exact dm offset byte member
  exact ⟨final,_,RunControl.steps_trans run tailRun,fullImageConsCpu_steps_trans core tailCore,
    frame.memory.trans (congrArg SectorLisp.X86.State.memory actual),frame.regs.trans (congrArg SectorLisp.X86.State.regs actual),
    rf,cf,df,finalQuiet,(fun caller below => (frame.stackWord caller).trans (callers caller below)),finalIp,finalQueue,finalCursor⟩

end SlispCompiler.Correctness
