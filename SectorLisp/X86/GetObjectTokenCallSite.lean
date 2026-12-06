import SectorLisp.X86.GetTokenSites

namespace SectorLisp.X86

/-- READ begins with the pinned E8 9D FF instruction at182. Its signed
relative displacement targets GetToken86 and pushes return address185. -/
def getObjectTokenCallInstruction : RuntimeCore.Instruction :=
  .base (.base (.core (.callRelative (BitVec.ofNat 16 0xff9d))))

theorem get_object_token_call_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 3).map (fun i => binaryByte (182+i)) ++ suffix)=
      some (getObjectTokenCallInstruction,3) := by
  cases suffix <;> rfl

theorem get_object_token_call_step {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=182) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st=
      some (RuntimeCore.execute auxiliary getObjectTokenCallInstruction 3 st) := by
  apply RuntimeCore.runtime_step_window code 182 3 entry (by decide) (by decide)
  exact get_object_token_call_certificate _

/-- An arbitrary admitted CALL step is inverted from the actual bytes;
no successful GetToken trace or token result is assumed here. -/
theorem get_object_token_call_actual {st out : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip=182)
    (actual : ArchitectureCore.Step st out) :
    ∃ auxiliary, out=RuntimeCore.execute auxiliary getObjectTokenCallInstruction 3 st := by
  have consumed := fetch_runtime_prefix code 182 3 entry (by decide) (by decide)
  have decoded := get_object_token_call_certificate ((fetch st).drop 3)
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded actual
  exact ⟨auxiliary,Option.some.inj (transition.symm.trans (get_object_token_call_step code entry auxiliary))⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_call_certificate
#print axioms SectorLisp.X86.get_object_token_call_step
#print axioms SectorLisp.X86.get_object_token_call_actual
