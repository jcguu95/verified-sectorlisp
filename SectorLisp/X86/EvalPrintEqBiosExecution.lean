import SectorLisp.X86.BiosExecution
import SectorLisp.X86.EvalPrintEqFixtureDirect

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

/-- The existing canonical action is a real non-BIOS RuntimeCore step when
its actual RuntimeCore decoder recognizes the current bytes. -/
theorem print_eq_canonical_cpu_step (st : State)
    (recognized : (RuntimeCore.decode (fetch st)).isSome=true) :
    RuntimeCore.Step st (printEqDirectAdvance st) := by
  cases decoded : RuntimeCore.decode (fetch st) with
  | none => simp [decoded] at recognized
  | some pair =>
    rcases pair with ⟨instruction,length⟩
    have architecture := ArchitectureCore.base_decode decoded
    refine ⟨false,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded,printEqDirectAdvance,architecture]

/-- An actual identity handler consumes zero firmware-body instructions and
one decoded IRET. INT still stores the actual flags/vector/return frame. -/
theorem print_eq_canonical_identity_call (st : State) {vector : Byte}
    {world after : BiosWorld} {event : BiosEvent}
    (decoded : ArchitectureCore.decode (fetch st)=some (.interrupt vector,2))
    (returned : ArchitectureCore.decode
      (fetch (interruptData st vector 2 (encodeFlags st.flags)))=some (.iret,1))
    (service : BiosService (interruptData st vector 2 (encodeFlags st.flags))
      (interruptData st vector 2 (encodeFlags st.flags)) world after event)
    (compatible : BiosVectorMatches vector event) :
    BiosMachineCall 2 st (printEqDirectAdvance (printEqDirectAdvance st)) world after event := by
  have call := BiosMachineCall.run decoded (flags_encode_decode st.flags)
    (ArchitectureCore.Steps.zero _) returned service compatible
  simpa only [printEqDirectAdvance,decoded,returned,Nat.zero_add] using call

/-- The actual request determines the environment event; no Lisp value or
register-preservation conclusion is supplied by the service relation. -/
theorem print_eq_identity_teletype {entered : State} (world : BiosWorld) (request : TeletypeRequest)
    (function : readByteReg entered .ah=BitVec.ofNat 8 0x0e)
    (requested : teletypeRequest entered=request) :
    BiosService entered entered world {world with teletype := world.teletype++[request]}
      (.teletype request) := by
  simpa only [requested] using BiosService.teletype (entered := entered) (exited := entered) world function

/-- The initialized full Eval fixture has one connected CPU/world execution:
all108 ordinary instructions and both actual INT/identity-IRET calls occur
in order, producing the actual E/Q requests and the recorded final world.
This remains the explicit identity BIOS model, not boot reachability or a
physical BIOS implementation proof. -/
theorem eval_print_eq_bios_execution :
    BiosExecution 112 evalPrintEqFixtureState evalPrintEqFixtureOut
      printEqFixtureWorld printEqDirectWorld2 [.teletype ⟨69,0,2⟩,.teletype ⟨81,0,2⟩] := by
  change BiosExecution 112 evalPrintEqFixtureState (printEqDirectTrace 112 evalPrintEqFixtureState)
    printEqFixtureWorld printEqDirectWorld2 [.teletype ⟨69,0,2⟩,.teletype ⟨81,0,2⟩]
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
  refine BiosExecution.service (count := 2) (n := 46)
    (print_eq_canonical_identity_call _ (vector := BitVec.ofNat 8 0x10)
      (world := printEqFixtureWorld) (after := printEqDirectWorld1)
      (event := .teletype ⟨69,0,2⟩) (by decide) (by decide) ?_ (by simp only [BiosVectorMatches])) ?_
  · apply print_eq_identity_teletype printEqFixtureWorld ⟨69,0,2⟩ <;> decide
  ·
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
    refine BiosExecution.service (count := 2) (n := 33)
      (print_eq_canonical_identity_call _ (vector := BitVec.ofNat 8 0x10)
        (world := printEqDirectWorld1) (after := printEqDirectWorld2)
        (event := .teletype ⟨81,0,2⟩) (by decide) (by decide) ?_ (by simp only [BiosVectorMatches])) ?_
    · apply print_eq_identity_teletype printEqDirectWorld1 ⟨81,0,2⟩ <;> decide
    ·
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      apply BiosExecution.cpu (print_eq_canonical_cpu_step _ (by decide))
      exact BiosExecution.zero _ _

end SectorLisp.X86

#print axioms SectorLisp.X86.print_eq_canonical_cpu_step
#print axioms SectorLisp.X86.print_eq_canonical_identity_call
#print axioms SectorLisp.X86.print_eq_identity_teletype
#print axioms SectorLisp.X86.eval_print_eq_bios_execution
