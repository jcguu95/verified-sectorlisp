import SlispCompiler.Correctness.FullImageConcreteSourceWorldObserved
import SlispCompiler.Correctness.FullImageApplyAtomSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyEqSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyCarSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyCdrSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyConsSourceKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
import SectorLisp.AssemblyConcreteEffectProjection
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- All five pure source Apply rules construct the actual common firmware
child goal at the original reserve. No machine implementation or successful
history is assumed. Aided by Muse Spark and Codex. -/
theorem fullImage_apply_padded_pure_source_no_observations
    {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.atom ∨ AssemblyLisp.builtinKind symbol=.eq ∨
      AssemblyLisp.builtinKind symbol=.car ∨ AssemblyLisp.builtinKind symbol=.cdr ∨ AssemblyLisp.builtinKind symbol=.cons) :
    observations=[] := by
  cases source <;> simp_all

theorem fullCompile_apply_padded_atom_source_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.atom) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro worldBefore worldAfter observed spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have originalSource := SectorLisp.X86.runtime_apply_padded_resource_budget_erases source
  have empty := fullImage_apply_padded_pure_source_no_observations source (Or.inl kind)
  subst observations
  have same : worldBefore=worldAfter := Option.some.inj observed
  subst worldAfter
  obtain ⟨model,projection,sourceSize,first,rest,final,events,cell,resultEq,run,cpu,core,bios,resultArch,resultWord,resultBound,returnIP,returnSP,common,loaded,words,resumed,returnedStub,returnedKeyboard⟩ :=
    fullCompile_apply_atom_source_keyboard_bios_events
      (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩) worldBefore auxiliary auxiliary auxiliary profiles haltProfile waitProfile
      compiled pre stub keyboard data originalSource kind operatorWord argumentWord entry upper platform quiet
  exact ⟨final,10,events,keyboardCursor,run,core,bios,model,
    FullImageApplySourceExecutionFirmwareReturn.of_call resultWord resultBound returnIP returnSP common loaded (fun offset _above _bounded => words offset) resumed returnedStub,loaded,returnedKeyboard⟩

theorem fullCompile_apply_padded_eq_source_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.eq) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro worldBefore worldAfter observed spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have originalSource := SectorLisp.X86.runtime_apply_padded_resource_budget_erases source
  have empty := fullImage_apply_padded_pure_source_no_observations source (Or.inr (Or.inl kind))
  subst observations
  have same : worldBefore=worldAfter := Option.some.inj observed
  subst worldAfter
  obtain ⟨model,projection,sourceSize,final,events,run,cpu,core,bios,resultWord,resultBound,returnIP,returnSP,common,loaded,words,resumed,returnedStub,returnedKeyboard⟩ :=
    fullCompile_apply_eq_source_keyboard_bios_events
      (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩) worldBefore auxiliary auxiliary auxiliary profiles haltProfile waitProfile
      compiled pre stub keyboard data originalSource kind operatorWord argumentWord entry upper platform quiet
  exact ⟨final,21,events,keyboardCursor,run,core,bios,model,
    FullImageApplySourceExecutionFirmwareReturn.of_call resultWord resultBound returnIP returnSP common loaded (fun offset _above _bounded => words offset) resumed returnedStub,loaded,returnedKeyboard⟩

theorem fullCompile_apply_padded_car_source_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.car) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro worldBefore worldAfter observed spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have originalSource := SectorLisp.X86.runtime_apply_padded_resource_budget_erases source
  have empty := fullImage_apply_padded_pure_source_no_observations source (Or.inr (Or.inr (Or.inl kind)))
  subst observations
  have same : worldBefore=worldAfter := Option.some.inj observed
  subst worldAfter
  obtain ⟨model,projection,sourceSize,first,rest,other,final,events,cell,secondCell,run,cpu,core,bios,resultWord,resultBound,returnIP,returnSP,common,loaded,words,resumed,returnedStub,returnedKeyboard⟩ :=
    fullCompile_apply_car_source_keyboard_bios_events
      (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩) worldBefore auxiliary profiles haltProfile waitProfile
      compiled pre stub keyboard data originalSource kind operatorWord argumentWord entry upper platform quiet
  exact ⟨final,14,events,keyboardCursor,run,core,bios,model,
    FullImageApplySourceExecutionFirmwareReturn.of_call resultWord resultBound returnIP returnSP common loaded (fun offset _above _bounded => words offset) resumed returnedStub,loaded,returnedKeyboard⟩

theorem fullCompile_apply_padded_cdr_source_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.cdr) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro worldBefore worldAfter observed spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have originalSource := SectorLisp.X86.runtime_apply_padded_resource_budget_erases source
  have empty := fullImage_apply_padded_pure_source_no_observations source (Or.inr (Or.inr (Or.inr (Or.inl kind))))
  subst observations
  have same : worldBefore=worldAfter := Option.some.inj observed
  subst worldAfter
  obtain ⟨model,projection,sourceSize,first,rest,other,final,events,cell,secondCell,run,cpu,core,bios,resultWord,resultBound,returnIP,returnSP,common,loaded,words,resumed,returnedStub,returnedKeyboard⟩ :=
    fullCompile_apply_cdr_source_keyboard_bios_events
      (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩) worldBefore auxiliary profiles haltProfile waitProfile
      compiled pre stub keyboard data originalSource kind operatorWord argumentWord entry upper platform quiet
  exact ⟨final,17,events,keyboardCursor,run,core,bios,model,
    FullImageApplySourceExecutionFirmwareReturn.of_call resultWord resultBound returnIP returnSP common loaded (fun offset _above _bounded => words offset) resumed returnedStub,loaded,returnedKeyboard⟩

theorem fullCompile_apply_padded_cons_source_resource_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.cons) :
    ∀ worldBefore worldAfter, SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.atom symbol) arguments localEnvironment result observations sourceReserve worldBefore worldAfter := by
  intro worldBefore worldAfter observed spareReserve before keyboardCursor pre stub data keyboard entry operatorWord argumentWord functionBound argumentsBound upper staticBound invariant platform quiet
  have originalSource := SectorLisp.X86.runtime_apply_padded_resource_budget_erases source
  have empty := fullImage_apply_padded_pure_source_no_observations source (Or.inr (Or.inr (Or.inr (Or.inr kind))))
  subst observations
  have same : worldBefore=worldAfter := Option.some.inj observed
  subst worldAfter
  obtain ⟨model,projection,sourceSize,final,events,run,core,bios,resultWord,resultBound,returnIP,returnSP,nextStatic,common,loaded,words,resumed,returnedStub,returnedKeyboard⟩ :=
    fullCompile_apply_cons_source_keyboard_bios_events
      (AssemblyConcrete.projectedEffects SectorLisp.X86.readerMachineContext ⟨0,2⟩) worldBefore auxiliary profiles haltProfile waitProfile
      compiled pre stub keyboard data originalSource kind (by omega) staticBound operatorWord argumentWord entry upper platform quiet
  exact ⟨final,31,events,keyboardCursor,run,core,bios,model,
    FullImageApplySourceExecutionFirmwareReturn.of_call resultWord resultBound returnIP returnSP common loaded (fun offset _above bounded => words offset bounded) resumed returnedStub,loaded,returnedKeyboard⟩
end SlispCompiler.Correctness

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
theorem fullCompile_apply_padded_pure_compiler_source_moving_keyboard_bios_goal
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit sourceReserve symbol : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    {semantic output : AssemblyConcrete.RuntimeEvalState} {arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit semantic (.atom symbol) arguments localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.atom ∨ AssemblyLisp.builtinKind symbol=.eq ∨
      AssemblyLisp.builtinKind symbol=.car ∨ AssemblyLisp.builtinKind symbol=.cdr ∨ AssemblyLisp.builtinKind symbol=.cons) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
      (.atom symbol) arguments localEnvironment result observations sourceReserve semantic.eval.world output.eval.world := by
  have observed := fullImage_padded_apply_source_world_observed source
  rcases kind with atom | eq | car | cdr | cons
  · exact fullCompile_apply_padded_atom_source_resource_moving_keyboard_bios_goal auxiliary compiled source atom _ _ observed
  · exact fullCompile_apply_padded_eq_source_resource_moving_keyboard_bios_goal auxiliary compiled source eq _ _ observed
  · exact fullCompile_apply_padded_car_source_resource_moving_keyboard_bios_goal auxiliary compiled source car _ _ observed
  · exact fullCompile_apply_padded_cdr_source_resource_moving_keyboard_bios_goal auxiliary compiled source cdr _ _ observed
  · exact fullCompile_apply_padded_cons_source_resource_moving_keyboard_bios_goal auxiliary compiled source cons _ _ observed
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_apply_padded_pure_source_no_observations
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_atom_source_resource_moving_keyboard_bios_goal
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_eq_source_resource_moving_keyboard_bios_goal
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_car_source_resource_moving_keyboard_bios_goal
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_cdr_source_resource_moving_keyboard_bios_goal
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_cons_source_resource_moving_keyboard_bios_goal
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_pure_compiler_source_moving_keyboard_bios_goal
