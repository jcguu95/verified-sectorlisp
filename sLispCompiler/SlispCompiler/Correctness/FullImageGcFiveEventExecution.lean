import SlispCompiler.Correctness.FullImageGcStackContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCmpRepMovArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2
    (SectorLisp.X86.execute .repMovsb 2
      (SectorLisp.X86.execute (.aluByte .cmp .al (.immediate 0)) 2 before))

theorem fullImageGcArchitectureCore_steps_trans {n m : Nat}
    {before middle final : ArchitecturalState}
    (first : SectorLisp.X86.ArchitectureCore.Steps n before middle)
    (second : SectorLisp.X86.ArchitectureCore.Steps m middle final) :
    SectorLisp.X86.ArchitectureCore.Steps (n+m) before final := by
  induction first with
  | zero => simpa using second
  | succ stepped remaining ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      SectorLisp.X86.ArchitectureCore.Steps.succ stepped (ih second)

/-- Five actual neighboring compiler-runtime instructions, including
all REP and stack bus epochs, share one event execution witness. -/
theorem fullCompile_gc_cmp_rep_mov_pop_ret_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 461)
    (queued : before.bus.machine.prefetch.bytes = [0x3c])
    (next : before.bus.machine.prefetch.nextOffset = 462)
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
    (ds : before.bus.machine.arch.segments .ds = 0x7c0)
    (es : before.bus.machine.arch.segments .es = 0x7c0)
    (sourceBound : (before.bus.machine.arch.regs .si).toNat +
      (before.bus.machine.arch.regs .cx).toNat < 65536)
    (destinationBound : (before.bus.machine.arch.regs .di).toNat +
      (before.bus.machine.arch.regs .cx).toNat < 65536) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
        events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.execute .ret 1
        (SectorLisp.X86.execute (.pop .dx) 1 (fullImageGcCmpRepMovArch before.bus.machine.arch)) ∧
      final.world = (fullImageGcCmpRepMovArch before.bus.machine.arch).memory ∧
      final.inputs = before.inputs ∧
      final.bus.machine.arch.ip = SectorLisp.X86.read16
        (fullImageGcCmpRepMovArch before.bus.machine.arch).memory
        (SectorLisp.X86.physical ((fullImageGcCmpRepMovArch before.bus.machine.arch).segments .ss)
          ((fullImageGcCmpRepMovArch before.bus.machine.arch).regs .sp + 2)) ∧
      final.bus.machine.prefetch.bytes = [] ∧
      final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      final.bus.machine.arch.memory = final.world ∧ RuntimePatchesLoaded image final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,events,trace,core,arch,world,inputs,queue,cursor,outIdle,outAck,outBoundary,
      outOwner,outRunning,outReset,runtimeMiddle,grantMiddle,decisionMiddle,
      unlockedMiddle,nmiMiddle,trapMiddle,entryMiddle,segmentsMiddle⟩ :=
    fullCompile_gc_cmp_rep_mov_event_execution profiles haltProfile waitProfile compiled runtime cs
      entry queued next owner platform coherent running noReset previousReset boundary idle
      noAcknowledge decision unlocked noGrant noNmi noIntr noTrap forward ds es sourceBound destinationBound
  have coherentMiddle : middle.world = middle.bus.machine.arch.memory := by
    rw [arch,world]
    rfl
  have csMiddle : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [segmentsMiddle]
    exact cs
  have resetMiddle : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intrMiddle : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  obtain ⟨final,stackEvents,stackTrace,stackCore,stackArch,stackWorld,stackInputs,
      stackDx,stackSp,stackIp,stackQueue,stackCursor,stackMemory,stackFlags,stackSegments,runtimeFinal,stackQuiet⟩ :=
    fullCompile_gc_pop_ret_event_execution profiles haltProfile waitProfile compiled runtimeMiddle
      csMiddle entryMiddle queue cursor outOwner platform coherentMiddle outRunning resetMiddle
      outReset outBoundary outIdle outAck decisionMiddle unlockedMiddle grantMiddle nmiMiddle intrMiddle trapMiddle
  have finalArch : final.bus.machine.arch = SectorLisp.X86.execute .ret 1
      (SectorLisp.X86.execute (.pop .dx) 1 (fullImageGcCmpRepMovArch before.bus.machine.arch)) := by
    rw [stackArch,arch]
    rfl
  have finalWorld : final.world = (fullImageGcCmpRepMovArch before.bus.machine.arch).memory := by
    rw [stackWorld,coherentMiddle,arch]
    rfl
  have finalIp : final.bus.machine.arch.ip = SectorLisp.X86.read16
      (fullImageGcCmpRepMovArch before.bus.machine.arch).memory
      (SectorLisp.X86.physical ((fullImageGcCmpRepMovArch before.bus.machine.arch).segments .ss)
        ((fullImageGcCmpRepMovArch before.bus.machine.arch).regs .sp + 2)) := by
    rw [stackIp,arch]
    rfl
  have finalMemory : final.bus.machine.arch.memory = final.world := by
    rw [stackMemory,stackWorld]
    exact coherentMiddle.symm
  exact ⟨final,_,RunControl.steps_trans trace stackTrace,
    fullImageGcArchitectureCore_steps_trans core stackCore,finalArch,finalWorld,
    stackInputs.trans inputs,finalIp,stackQueue,stackCursor,finalMemory,runtimeFinal,{ stackQuiet with inputs := stackQuiet.inputs.trans inputs }⟩

end SlispCompiler.Correctness
