import SlispCompiler.Correctness.FullImageIretEvents

/- Handler entry and real IRET restore explicit event control contracts.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem FullImageInterruptEntry.atReady_quiet {before : InputControl.State Memory} (vector : Byte) (image : Word)
    (noReset : before.inputs.reset=false) (previousReset : before.previousReset=false)
    (owner : before.bus.machine.busOwner=.cpu) (idle : before.bus.cycleActive=false)
    (ack : before.bus.acknowledge=none) (unlocked : before.bus.machine.locked=false)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    FullImageGcRecursiveEventQuiet before (FullImageInterruptEntry.atReady before vector image) := by
  open FullImageInterruptEntry in
    have grant : BusControl.grantDecision (atReady before vector image).bus (atReady before vector image).inputs.hold=none := by
      have same : BusControl.grantDecision (atReady before vector image).bus (atReady before vector image).inputs.hold=BusControl.grantDecision before.bus before.inputs.hold := by
        unfold BusControl.grantDecision
        rw [ack,unlocked]
        rfl
      exact same.trans noGrant
  have decision : InterruptControl.chooseBoundary (FullImageInterruptEntry.atReady before vector image).bus.machine.arch.flags
      (FullImageInterruptEntry.atReady before vector image).bus.machine.pending
      (FullImageInterruptEntry.atReady before vector image).bus.machine.recognition
      (FullImageInterruptEntry.atReady before vector image).inputs.intr=.executeNext := by
    simp [FullImageInterruptEntry.atReady,FullImageInterruptEntry.atCompleted,FullImageInterruptEntry.atFrame,
      InputControl.fromLifecycle,InputControl.toLifecycle,InterruptLifecycle.ready,InterruptLifecycle.finishEntry,
      InterruptLifecycle.consumeCause,Prefetch.reinitialize,InterruptControl.chooseBoundary,noNmi,noIntr]
  exact ⟨rfl,rfl,rfl,rfl,owner,rfl,noReset,previousReset,rfl,idle,rfl,rfl,noNmi,noIntr,rfl,grant,decision⟩

theorem FullImageIret.returned_quiet (profiles : ExecutionData.Profiles) {before : InputControl.State Memory}
    (quiet : FullImageGcRecursiveEventQuiet before before)
    (restoredTrap : (SectorLisp.X86.iretData before.bus.machine.arch).flags.trap=false) :
    FullImageGcRecursiveEventQuiet before (FullImageIret.returned profiles before) := by
  have grant : BusControl.grantDecision (FullImageIret.returned profiles before).bus (FullImageIret.returned profiles before).inputs.hold=none := by
    simpa [FullImageIret.returned,FullImageIret.retired,FullImageIret.data,InputControl.afterInstruction,
      ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshByteConsumed,
      Retirement.finishData,Retirement.needsQueueReset,Prefetch.reinitialize,BusControl.grantDecision,quiet.unlocked] using quiet.noGrant
  have decision : InterruptControl.chooseBoundary (FullImageIret.returned profiles before).bus.machine.arch.flags
      (FullImageIret.returned profiles before).bus.machine.pending (FullImageIret.returned profiles before).bus.machine.recognition
      (FullImageIret.returned profiles before).inputs.intr=.executeNext := by
    cases sampling : profiles.trapSampling <;>
      simp [FullImageIret.returned,FullImageIret.retired,FullImageIret.data,InputControl.afterInstruction,
        ExecutionPhases.retire,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshByteConsumed,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
        Prefetch.reinitialize,InterruptControl.chooseBoundary,sampling,quiet.noNmi,quiet.noIntr]
  have noTrap : (FullImageIret.returned profiles before).bus.machine.arch.flags.trap=false := by
    rw [(FullImageIret.returned_frame profiles before).1];exact restoredTrap
  exact ⟨rfl,rfl,rfl,rfl,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,
    rfl,quiet.noNmi,quiet.noIntr,noTrap,grant,decision⟩

end SlispCompiler.Correctness
