import SlispCompiler.Correctness.FullImageInternMovsbEventExecution
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual retired MOVSB retains arbitration and a quiet next boundary.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_movsb_returned_ready (queued : Bool) (site : Nat) (profiles : ExecutionData.Profiles)
    {before out : InputControl.State Memory}
    (ready : FullImageNativeEventReady before before)
    (actual : out.bus.machine.arch=SectorLisp.X86.execute .repMovsb 2 before.bus.machine.arch)
    (world : out.world=out.bus.machine.arch.memory) (inputs : out.inputs=before.inputs)
    (idle : out.bus.cycleActive=false) (ack : out.bus.acknowledge=none) (boundary : out.phase=.boundary)
    (bus : out.bus={before.bus with machine:=(Retirement.finishData (.string .movs .byte) before.bus.machine
      {fullImageInternMovsbConsumed queued before.bus.machine site with arch:=out.bus.machine.arch} .completed profiles.trapSampling)})
    (reset : out.previousReset=false) : FullImageNativeEventReady before out := by
  have trap : out.bus.machine.arch.flags.trap=before.bus.machine.arch.flags.trap := by
    rw [actual,SectorLisp.X86.execute_repMovsb]
    exact congrArg (fun flags : Flags => flags.trap) (SectorLisp.X86.repMovsbData_flags before.bus.machine.arch)
  have control : out.bus.machine.busOwner=before.bus.machine.busOwner ∧ out.bus.machine.mode=.running ∧
      out.bus.machine.pending.nmi=before.bus.machine.pending.nmi ∧ out.bus.machine.locked=false := by
    rw [bus]
    cases queued <;> by_cases even : site%2=0
    all_goals simp only [fullImageInternMovsbConsumed,Bool.false_eq_true,even,ite_true,ite_false] <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have grant : BusControl.grantDecision out.bus out.inputs.hold=none := by
    rw [inputs,bus]
    cases queued <;> by_cases even : site%2=0
    all_goals simpa [BusControl.grantDecision,fullImageInternMovsbConsumed,fullImageFreshTwoConsumed,
      fullImageFreshOddPairConsumed,fullImageGcPairConsumed,Retirement.finishData,Retirement.needsQueueReset,
      even,ready.unlocked] using ready.noGrant
  have decision : InterruptControl.chooseBoundary out.bus.machine.arch.flags out.bus.machine.pending out.bus.machine.recognition out.inputs.intr=.executeNext := by
    rw [inputs,bus]
    cases queued <;> by_cases even : site%2=0
    all_goals cases sampling : profiles.trapSampling <;>
      simp [fullImageInternMovsbConsumed,fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
        InterruptControl.chooseBoundary,even,trap,ready.noTrap,ready.noNmi,ready.noIntr]
  exact ⟨world,inputs,control.1.trans ready.owner,control.2.1,
    by rw [inputs];exact ready.noReset,reset,boundary,idle,ack,control.2.2.2,control.2.2.1.trans ready.noNmi,
    by rw [inputs];exact ready.noIntr,trap.trans ready.noTrap,grant,decision⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_movsb_returned_ready
