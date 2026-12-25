import SlispCompiler.Correctness.FullImageGcRepController

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Completion and export are actual controller events, not a guessed IRET
or a conversion of an unfinished REP into an ordinary instruction. -/
theorem fullImageGcRep_complete_export {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (phase : before.phase = .primitiveBoundary false) (noReset : before.inputs.reset = false) :
    RunControl.Steps environment profiles haltProfile waitProfile (.repeating before)
      [.repeating .completed,.exported]
      (.ordinary (RepeatControl.asInput (RepeatControl.finish profiles before))) := by
  exact .next (RunControl.Step.repeating before (RepeatControl.finish profiles before) .completed
      (RepeatControl.Step.complete before phase noReset))
    (.next (RunControl.Step.exported (RepeatControl.finish profiles before)
      (RepeatControl.asInput (RepeatControl.finish profiles before))
      (RepeatControl.Export.completed _ rfl noReset)) (.refl _))

/-- Finite CX induction constructs all bus epochs, primitive boundaries,
resumptions, retirement and export in the actual general event dispatcher.
The pure loop appears only as the derived architectural endpoint. -/
theorem fullImageGcRep_execution_count_control (n : Nat)
    {before : RepeatControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRepQuiet before) (phase : before.phase = .iteration)
    (count : (before.bus.machine.arch.regs .cx).toNat = n) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.repeating before)
        events (.ordinary out) ∧
      out.bus.machine.arch = SectorLisp.X86.setIp
        (SectorLisp.X86.repMovsbLoop n before.bus.machine.arch)
        (before.context.original.arch.ip + BitVec.ofNat 16 before.context.length) ∧
      out.world = (SectorLisp.X86.repMovsbLoop n before.bus.machine.arch).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch = before.bus.machine.prefetch ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary ∧
      out.bus = { before.bus with machine := (Retirement.finishData
        (.string before.context.operation before.context.width) before.context.original
        { before.bus.machine with arch := out.bus.machine.arch } .completed profiles.trapSampling) } ∧
      out.previousReset = false := by
  induction n generalizing before with
  | zero =>
    have empty : before.bus.machine.arch.regs .cx = 0 :=
      BitVec.eq_of_toNat_eq count
    let zero := fullImageGcRepZero before
    let out := RepeatControl.asInput (RepeatControl.finish profiles zero)
    have first := fullImageGcRep_zero_step profiles platform quiet phase empty
    have tail := fullImageGcRep_complete_export profiles haltProfile waitProfile
      (before := zero) (environment := environment) rfl quiet.noReset
    exact ⟨out,_,RunControl.Steps.next (RunControl.Step.repeating before zero _ first) tail,
      rfl,quiet.coherent,rfl,rfl,quiet.idle,quiet.noAcknowledge,rfl,rfl,rfl⟩
  | succ n ih =>
    have nonempty : before.bus.machine.arch.regs .cx ≠ 0 := by
      intro empty
      rw [empty] at count
      simp at count
    have nextCount : ((fullImageGcRepByte before).bus.machine.arch.regs .cx).toNat = n := by
      change (before.bus.machine.arch.regs .cx-1).toNat = n
      simp only [BitVec.toNat_sub,show (1 : Word).toNat = 1 by decide]
      have bounded := BitVec.isLt (before.bus.machine.arch.regs .cx)
      omega
    have first := fullImageGcRep_byte_step profiles platform quiet phase nonempty
    by_cases finished : n = 0
    · rw [finished] at nextCount ⊢
      have empty : before.bus.machine.arch.regs .cx-1 = 0 :=
        BitVec.eq_of_toNat_eq nextCount
      have phaseFalse : (fullImageGcRepByte before).phase = .primitiveBoundary false := by
        change RepeatControl.Phase.primitiveBoundary ((before.bus.machine.arch.regs .cx-1) != 0) =
          .primitiveBoundary false
        rw [empty]
        rfl
      let out := RepeatControl.asInput (RepeatControl.finish profiles (fullImageGcRepByte before))
      have tail := fullImageGcRep_complete_export profiles haltProfile waitProfile
        (environment := environment) phaseFalse quiet.noReset
      exact ⟨out,_,RunControl.Steps.next
        (RunControl.Step.repeating before (fullImageGcRepByte before) _ first) tail,
        rfl,rfl,rfl,rfl,quiet.idle,quiet.noAcknowledge,rfl,rfl,rfl⟩
    · have nextNonempty : before.bus.machine.arch.regs .cx-1 ≠ 0 := by
        intro empty
        change (before.bus.machine.arch.regs .cx-1).toNat = n at nextCount
        rw [empty] at nextCount
        simp only [show (0 : Word).toNat = 0 by decide] at nextCount
        exact finished nextCount.symm
      have phaseTrue : (fullImageGcRepByte before).phase = .primitiveBoundary true := by
        change RepeatControl.Phase.primitiveBoundary ((before.bus.machine.arch.regs .cx-1) != 0) =
          .primitiveBoundary true
        apply congrArg RepeatControl.Phase.primitiveBoundary
        exact bne_iff_ne.mpr nextNonempty
      have nextQuiet := fullImageGcRepResumed_quiet quiet
      obtain ⟨out,events,trace,arch,world,inputs,prefetch,idle,noAcknowledge,boundary,bus,previousReset⟩ :=
        ih nextQuiet rfl nextCount
      have resumed : RepeatControl.Step environment profiles (fullImageGcRepByte before)
          .resumed (fullImageGcRepResumed before) :=
        RepeatControl.Step.resume _ phaseTrue quiet.noReset (fullImageGcRepByte_quiet quiet).decision
      exact ⟨out,_,RunControl.Steps.next
        (RunControl.Step.repeating before (fullImageGcRepByte before) _ first)
        (RunControl.Steps.next (RunControl.Step.repeating (fullImageGcRepByte before)
          (fullImageGcRepResumed before) .resumed resumed) trace),
        arch,world,inputs,prefetch,idle,noAcknowledge,boundary,bus,previousReset⟩

/-- Compatibility projection of the stronger constructed execution. -/
theorem fullImageGcRep_execution_count (n : Nat)
    {before : RepeatControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRepQuiet before) (phase : before.phase = .iteration)
    (count : (before.bus.machine.arch.regs .cx).toNat = n) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.repeating before)
        events (.ordinary out) ∧
      out.bus.machine.arch = SectorLisp.X86.setIp
        (SectorLisp.X86.repMovsbLoop n before.bus.machine.arch)
        (before.context.original.arch.ip + BitVec.ofNat 16 before.context.length) ∧
      out.world = (SectorLisp.X86.repMovsbLoop n before.bus.machine.arch).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch = before.bus.machine.prefetch ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary := by
  obtain ⟨out,events,trace,arch,world,inputs,prefetch,idle,noAcknowledge,boundary,_,_⟩ :=
    fullImageGcRep_execution_count_control n profiles haltProfile waitProfile platform quiet phase count
  exact ⟨out,events,trace,arch,world,inputs,prefetch,idle,noAcknowledge,boundary⟩

theorem fullImageGcRep_execution {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRepQuiet before) (phase : before.phase = .iteration) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.repeating before)
        events (.ordinary out) ∧
      out.bus.machine.arch = SectorLisp.X86.setIp (SectorLisp.X86.repMovsbData before.bus.machine.arch)
        (before.context.original.arch.ip + BitVec.ofNat 16 before.context.length) ∧
      out.world = (SectorLisp.X86.repMovsbData before.bus.machine.arch).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch = before.bus.machine.prefetch ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary :=
  fullImageGcRep_execution_count _ profiles haltProfile waitProfile platform quiet phase rfl

theorem fullImageGcRep_execution_control {before : RepeatControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRepQuiet before) (phase : before.phase = .iteration) :
    ∃ out events,
      RunControl.Steps environment profiles haltProfile waitProfile (.repeating before)
        events (.ordinary out) ∧
      out.bus.machine.arch = SectorLisp.X86.setIp (SectorLisp.X86.repMovsbData before.bus.machine.arch)
        (before.context.original.arch.ip + BitVec.ofNat 16 before.context.length) ∧
      out.world = (SectorLisp.X86.repMovsbData before.bus.machine.arch).memory ∧
      out.inputs = before.inputs ∧ out.bus.machine.prefetch = before.bus.machine.prefetch ∧
      out.bus.cycleActive = false ∧ out.bus.acknowledge = none ∧ out.phase = .boundary ∧
      out.bus = { before.bus with machine := (Retirement.finishData
        (.string before.context.operation before.context.width) before.context.original
        { before.bus.machine with arch := out.bus.machine.arch } .completed profiles.trapSampling) } ∧
      out.previousReset = false :=
  fullImageGcRep_execution_count_control _ profiles haltProfile waitProfile platform quiet phase rfl

end SlispCompiler.Correctness
