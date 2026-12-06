import SectorLisp.X86.EvlisNil
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The four fixed NIL Evlis instructions are ordinary CPU instructions.
TEST's auxiliary bit is admitted explicitly; no firmware transition is used. -/
theorem evlis_nil_runtime_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 223) (nil : st.regs .di = 0) (auxiliary : Bool) :
    RuntimeCore.Steps 4 st (evlisNil2 auxiliary st) := by
  have testCode : RuntimeCodeLoaded (evlisTest auxiliary st) := loaded
  have frame := evlis_dispatch_frame auxiliary st
  have dispatchCode : RuntimeCodeLoaded (evlisDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have dispatchIp : (evlisDispatch auxiliary st).ip = 249 := by
    rw [evlis_dispatch_ip auxiliary entry,(evlis_test_zero auxiliary st).mpr nil]
    rfl
  have returnCode : RuntimeCodeLoaded (evlisNil1 auxiliary st) := dispatchCode
  have returnIp : (evlisNil1 auxiliary st).ip = 250 := by
    change (evlisDispatch auxiliary st).ip+1=250
    rw [dispatchIp]
    rfl
  exact .succ ⟨auxiliary,evlis_site_step loaded .test entry auxiliary⟩
    (.succ ⟨false,evlis_site_step testCode .empty (evlis_test_ip auxiliary entry) false⟩
      (.succ ⟨false,evlis_site_step dispatchCode .returnValue dispatchIp false⟩
        (.succ ⟨false,evlis_site_step returnCode .returnCaller returnIp false⟩ (.zero _))))

/-- Every actual four-step NIL Evlis execution preserves the BIOS world and
has no observable events. Its TEST AF choice is recovered from that execution. -/
theorem evlis_nil_actual_world {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 223) (nil : st.regs .di = 0)
    (actual : ArchitectureCore.Steps 4 st out) (world : BiosWorld) :
    BiosExecution 4 st out world world [] := by
  cases actual with
  | succ first rest =>
    cases rest with
    | succ second suffix =>
      have prefixRun := ArchitectureCore.Steps.succ first
        (ArchitectureCore.Steps.succ second (ArchitectureCore.Steps.zero _))
      obtain ⟨auxiliary,same⟩ := evlis_dispatch_actual loaded entry prefixRun
      cases same
      have equal := ArchitectureCore.full_trace_exact (evlis_nil_suffix loaded entry nil auxiliary) suffix
      rw [equal]
      exact bios_execution_base_steps (evlis_nil_runtime_execution loaded entry nil auxiliary) world

/-- Concrete NIL Evlis couples the real CPU/world trace, semantic NIL rule,
and complete return representation. This base case has no recursive machine
hypothesis or primitive-world-law premise. General Evlis remains separate. -/
theorem evlis_nil_world_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} (environment : Ptr)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 223) (nil : st.regs .di = 0) :
    ∃ out : State,
      ArchitectureCore.Steps 4 st out ∧
      BiosExecution 4 st out semantic.world semantic.world [] ∧
      EvlisProcedurePost semantic semantic st out (.atom 0) ∧
      AssemblyLisp.Evlis effects semantic (.atom 0) environment semantic (.atom 0) [] ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual →
        BiosExecution 4 st actual semantic.world semantic.world [] ∧
        EvlisProcedurePost semantic semantic st actual (.atom 0) ∧
        AssemblyLisp.Evlis effects semantic (.atom 0) environment semantic (.atom 0) []) := by
  have execution := evlis_nil_execution (effects := effects) (environment := environment) rep loaded entry nil
  have witness := execution.1 false
  refine ⟨evlisNil2 false st,witness.1,
    bios_execution_base_steps (evlis_nil_runtime_execution loaded entry nil false) semantic.world,
    witness.2.1,witness.2.2,?_⟩
  intro actual observed
  have refinement := execution.2 actual observed
  exact ⟨evlis_nil_actual_world loaded entry nil observed semantic.world,refinement.1,refinement.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_nil_runtime_execution
#print axioms SectorLisp.X86.evlis_nil_actual_world
#print axioms SectorLisp.X86.evlis_nil_world_refines
