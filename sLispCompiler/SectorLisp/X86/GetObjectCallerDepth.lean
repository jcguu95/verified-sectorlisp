import SectorLisp.X86.GetObjectCallerCut

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Any bounded internal save depth differs from the caller-return SP,
even under16-bit modular arithmetic. Depth65534 is excluded because it
would be exactly the caller's +2 modulo65536. -/
theorem get_object_internal_depth_active {original st : State} {depth : Nat}
    (bounded : depth<65534) (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth) :
    ¬internCallerBoundary original st := by
  intro stopped
  change st.regs .sp=original.regs .sp+BitVec.ofNat 16 2 at stopped
  rw [stack] at stopped
  have number := congrArg BitVec.toNat stopped
  have bound := (original.regs .sp).isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at number
  omega

/-- A decoded non118 IP at an internal stack depth cannot reach either
operational READ marker. This says nothing about a Lisp result. -/
theorem get_object_internal_marker_active {original st : State} {depth : Nat} {offset : Word}
    (entry : st.ip=offset) (apart : offset≠118) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth) :
    ¬getObjectScanOrCaller original st := by
  intro hit
  rcases hit with ip | caller
  · exact apart (entry.symm.trans ip)
  · exact get_object_internal_depth_active bounded stack caller

/-- Actual Until nonemptiness is derived from the operational IP/SP guard,
without a known successful scanner endpoint or selected instruction count. -/
theorem get_object_internal_marker_count {original st out : State} {depth count : Nat} {offset : Word}
    {world after : BiosWorld} {events : List BiosEvent}
    (entry : st.ip=offset) (apart : offset≠118) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact get_object_internal_marker_active entry apart bounded stack stopped

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_internal_depth_active
#print axioms SectorLisp.X86.get_object_internal_marker_active
#print axioms SectorLisp.X86.get_object_internal_marker_count
