import SectorLisp.X86.GetObjectTokenCallSite
import SectorLisp.X86.GetObjectTokenPrelude
import SectorLisp.X86.GetTokenUntilDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Invert READ's actual182 CALL while retaining the very same first-stop
execution tail. The fixed bytes derive the called state; neither a token
result nor a successful GetToken execution is supplied as a premise. -/
theorem get_object_token_until_call {halt : State → Prop} {count : Nat} {before stopped : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=182) (stop : stopped.ip=118)
    (run : BiosExecutionUntil halt count before stopped world after events) :
    ∃ remaining, count=1+remaining ∧
      BiosExecutionUntil halt remaining (getObjectTokenCall before) stopped world after events := by
  have consumed := fetch_runtime_prefix code 182 3 entry (by decide) (by decide)
  have decoded := get_object_token_call_certificate ((fetch before).drop 3)
  rw [←consumed,List.take_append_drop] at decoded
  obtain ⟨remaining,middle,countEqual,active,first,tail⟩ := bios_until_cpu_head decoded
    (token_until_before_stop entry (by decide) stop run) run
  obtain ⟨auxiliary,same⟩ := get_object_token_call_actual code entry (ArchitectureCore.base_step_lift first)
  have fixed : RuntimeCore.execute auxiliary getObjectTokenCallInstruction 3 before=getObjectTokenCall before := rfl
  rw [same,fixed] at tail
  exact ⟨remaining,by omega,tail⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_token_until_call
