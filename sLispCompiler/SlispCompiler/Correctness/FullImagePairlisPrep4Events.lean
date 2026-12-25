import SlispCompiler.Correctness.FullImagePairlisPrep4Source

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisPrep4Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImagePairlisFirstConsCallReturned profiles (fullImagePairlisPrep3Returned profiles before)

/-- Actual349→240 has one four-step event/Core endpoint with source-derived
Cons arguments, real358, saved parameter cdr and all original caller words. -/
theorem fullCompile_pairlis_prep4_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve childReserve : Nat} {parameters arguments p ps q qs localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 4+childReserve ≤ reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments = some (q,qs))
    (parameterWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr parameters)
    (argumentField : before.bus.machine.arch.regs .si = SectorLisp.X86.encodePtr arguments+2)
    (argumentCar : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr q)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisLodsQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisPrep4Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch
        (fullImagePairlisPrep4Returned profiles before).bus.machine.arch ∧
      (fullImagePairlisPrep4Returned profiles before).bus.machine.arch = fullImagePairlisPrep4Arch before.bus.machine.arch ∧
      FullImagePairlisConsEntryPost image semantic before.bus.machine.arch
        (fullImagePairlisPrep4Returned profiles before).bus.machine.arch limit childReserve p ps q qs localEnvironment ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisPrep4Returned profiles before) := by
  obtain ⟨firstEvents,firstRun,firstCore,firstArch,firstCommon,firstQuiet⟩ :=
    fullCompile_pairlis_prep3_events profiles haltProfile waitProfile compiled pre (by omega : 2+(2+childReserve) ≤ reserve) platform quiet
  let middle := fullImagePairlisPrep3Returned profiles before
  let final := fullImagePairlisPrep4Returned profiles before
  obtain ⟨lastRun,lastCore,lastCommon,lastEntry,lastReturn,lastQuiet⟩ :=
    fullCompile_pairlis_first_cons_call_events (before := middle) profiles haltProfile waitProfile compiled firstCommon
      (by omega : 2+childReserve ≤ 2+childReserve) platform {firstQuiet with inputs := rfl}
  have lastArch : final.bus.machine.arch = fullImagePairlisFirstConsCallArch middle.bus.machine.arch :=
    fullImage_pairlis_first_cons_call_returned_arch profiles middle
  have same : final.bus.machine.arch = fullImagePairlisPrep4Arch before.bus.machine.arch := by
    rw [lastArch,firstArch];rfl
  have post : FullImagePairlisConsEntryPost image semantic before.bus.machine.arch final.bus.machine.arch
      limit childReserve p ps q qs localEnvironment := by
    rw [same]
    exact fullImage_pairlis_prep4_source compiled pre covered quiet.entry parameterCell argumentCell parameterWord argumentField argumentCar
  exact ⟨_,RunControl.steps_trans firstRun (.next lastRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans firstCore (.succ lastCore (.zero _)),same,post,
    {lastQuiet with inputs := lastQuiet.inputs.trans firstQuiet.inputs}⟩

end SlispCompiler.Correctness
