import SlispCompiler.Correctness.FullImageInternCmpsbController
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Finite CX induction constructs the actual interruptible controller trace,
ending on count exhaustion or newly posted unequal comparison. Aided by Muse Spark and Codex. -/
theorem fullImageInternCmpsbRep_complete_export {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (phase : before.phase=.primitiveBoundary false) (noReset : before.inputs.reset=false) :
    RunControl.Steps environment profiles haltProfile waitProfile (.repeating before)
      [.repeating .completed,.exported] (.ordinary (RepeatControl.asInput (RepeatControl.finish profiles before))) := by
  exact .next (RunControl.Step.repeating before (RepeatControl.finish profiles before) .completed
    (RepeatControl.Step.complete before phase noReset))
    (.next (RunControl.Step.exported (RepeatControl.finish profiles before) (RepeatControl.asInput (RepeatControl.finish profiles before))
      (RepeatControl.Export.completed _ rfl noReset)) (.refl _))

theorem fullImageInternCmpsbRep_execution_count_control (n : Nat)
    {before : RepeatControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageInternCmpsbRepQuiet before)
    (phase : before.phase=.iteration) (count : (before.bus.machine.arch.regs .cx).toNat=n) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.repeating before) events (.ordinary out) ∧
      out.bus.machine.arch=SectorLisp.X86.setIp (SectorLisp.X86.repeCmpsbLoop n before.bus.machine.arch)
        (before.context.original.arch.ip+BitVec.ofNat 16 before.context.length) ∧
      out.world=before.world ∧ out.inputs=before.inputs ∧ out.bus.machine.prefetch=before.bus.machine.prefetch ∧
      out.bus.cycleActive=false ∧ out.bus.acknowledge=none ∧ out.phase=.boundary ∧
      out.bus={before.bus with machine:=(Retirement.finishData (.string before.context.operation before.context.width)
        before.context.original {before.bus.machine with arch:=out.bus.machine.arch} .completed profiles.trapSampling)} ∧
      out.previousReset=false := by
  induction n generalizing before with
  | zero =>
    have empty : before.bus.machine.arch.regs .cx=0 := BitVec.eq_of_toNat_eq count
    let zero := fullImageInternCmpsbRepZero before
    let out := RepeatControl.asInput (RepeatControl.finish profiles zero)
    have first := fullImageInternCmpsbRep_zero_step profiles platform quiet phase empty
    have tail := fullImageInternCmpsbRep_complete_export profiles haltProfile waitProfile (before:=zero) (environment:=environment) rfl quiet.noReset
    exact ⟨out,_,.next (RunControl.Step.repeating before zero _ first) tail,rfl,rfl,rfl,rfl,quiet.idle,quiet.noAcknowledge,rfl,rfl,rfl⟩
  | succ n ih =>
    have nonempty : before.bus.machine.arch.regs .cx≠0 := by intro empty;rw [empty] at count;simp at count
    have nextCount : ((fullImageInternCmpsbRepByte before).bus.machine.arch.regs .cx).toNat=n := by
      change (before.bus.machine.arch.regs .cx-1).toNat=n
      simp only [BitVec.toNat_sub,show (1 : Word).toNat=1 by decide]
      have bounded := BitVec.isLt (before.bus.machine.arch.regs .cx)
      omega
    have first := fullImageInternCmpsbRep_byte_step profiles platform quiet phase nonempty
    let compared := fullImageInternCmpsbRepByteArch before
    have zf : compared.flags.zero=(SectorLisp.X86.cmpsbData before.bus.machine.arch).flags.zero := rfl
    by_cases continuing : n≠0 ∧ compared.flags.zero=true
    · have nextNonempty : before.bus.machine.arch.regs .cx-1≠0 := by
        intro empty;change (before.bus.machine.arch.regs .cx-1).toNat=n at nextCount
        rw [empty] at nextCount;simp only [show (0 : Word).toNat=0 by decide] at nextCount;exact continuing.1 nextCount.symm
      have phaseTrue : (fullImageInternCmpsbRepByte before).phase=.primitiveBoundary true := by
        change RepeatControl.Phase.primitiveBoundary (((before.bus.machine.arch.regs .cx-1)!=0) &&
          (SectorLisp.X86.cmpsbData before.bus.machine.arch).flags.zero)=RepeatControl.Phase.primitiveBoundary true
        rw [←zf,continuing.2,bne_iff_ne.mpr nextNonempty];rfl
      have nextQuiet := fullImageInternCmpsbRepResumed_quiet quiet
      obtain ⟨out,events,trace,arch,world,inputs,prefetch,idle,noAcknowledge,boundary,bus,previousReset⟩ := ih nextQuiet rfl nextCount
      have resumed : RepeatControl.Step environment profiles (fullImageInternCmpsbRepByte before) .resumed (fullImageInternCmpsbRepResumed before) := RepeatControl.Step.resume (fullImageInternCmpsbRepByte before) phaseTrue quiet.noReset
        (fullImageInternCmpsbRepByte_quiet quiet).decision
      have loop : SectorLisp.X86.repeCmpsbLoop (n+1) before.bus.machine.arch=SectorLisp.X86.repeCmpsbLoop n compared := by
        change (if compared.flags.zero then SectorLisp.X86.repeCmpsbLoop n compared else compared)=_
        rw [continuing.2];rfl
      exact ⟨out,_,.next (RunControl.Step.repeating before (fullImageInternCmpsbRepByte before) _ first)
        (.next (RunControl.Step.repeating (fullImageInternCmpsbRepByte before) (fullImageInternCmpsbRepResumed before) .resumed resumed) trace),
        by rw [loop];exact arch,world,inputs,prefetch,idle,noAcknowledge,boundary,bus,previousReset⟩
    · have stopped : n=0 ∨ compared.flags.zero=false := by
        by_cases empty : n=0
        · exact Or.inl empty
        · exact Or.inr (by cases z : compared.flags.zero with
                          | false => rfl
                          | true => exact False.elim (continuing ⟨empty,z⟩))
      have phaseFalse : (fullImageInternCmpsbRepByte before).phase=.primitiveBoundary false := by
        change RepeatControl.Phase.primitiveBoundary (((before.bus.machine.arch.regs .cx-1)!=0) &&
          (SectorLisp.X86.cmpsbData before.bus.machine.arch).flags.zero)=RepeatControl.Phase.primitiveBoundary false
        rcases stopped with empty | unequal
        · have wordEmpty : before.bus.machine.arch.regs .cx-1=0 := BitVec.eq_of_toNat_eq (nextCount.trans empty)
          rw [wordEmpty];rfl
        · rw [←zf,unequal];simp
      have loop : SectorLisp.X86.repeCmpsbLoop (n+1) before.bus.machine.arch=compared := by
        change (if compared.flags.zero then SectorLisp.X86.repeCmpsbLoop n compared else compared)=_
        rcases stopped with empty | unequal
        · rw [empty];cases compared.flags.zero <;> rfl
        · rw [unequal];rfl
      let out := RepeatControl.asInput (RepeatControl.finish profiles (fullImageInternCmpsbRepByte before))
      have tail := fullImageInternCmpsbRep_complete_export profiles haltProfile waitProfile (environment:=environment) phaseFalse quiet.noReset
      exact ⟨out,_,.next (RunControl.Step.repeating before (fullImageInternCmpsbRepByte before) _ first) tail,
        by rw [loop];rfl,rfl,rfl,rfl,quiet.idle,quiet.noAcknowledge,rfl,rfl,rfl⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImageInternCmpsbRep_complete_export
#print axioms SlispCompiler.Correctness.fullImageInternCmpsbRep_execution_count_control
