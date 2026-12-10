import SectorLisp.X86.InterpreterCpuPrefix
import SectorLisp.X86.GetTokenLoopDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Actual repeat88 MOV/CMP/JBE stays before118 and retains DI. -/
theorem get_token_loop_dispatch_prefix {before : State}
    (code : RuntimeCodeLoaded before) (entry : before.ip=88) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 3 before (getTokenLoopSkip before) world world [] ∧
      RuntimeCodeLoaded (getTokenLoopSkip before) ∧ GetTokenLoopDispatchPost before (getTokenLoopSkip before) := by
  have lookIp : (getTokenLoopLook before).ip=90 := by change before.ip+2=90; rw [entry]; rfl
  have compareIp : (getTokenLoopSpace before).ip=92 := by change (getTokenLoopLook before).ip+2=92; rw [lookIp]; rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook before) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace before) := lookCode
  have first := get_token_cpu_prefix code .look entry (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (getTokenLoopLook before) world world [] at first
  have second := get_token_cpu_prefix lookCode .space lookIp (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenLoopLook before) (getTokenLoopSpace before) world world [] at second
  have third := get_token_cpu_prefix compareCode .skip compareIp (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenLoopSpace before) (getTokenLoopSkip before) world world [] at third
  have full := get_token_loop_dispatch_execution code entry world
  exact ⟨by simpa only [List.nil_append] using bios_prefix_append first (bios_prefix_append second third),full.2.2.1,full.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_dispatch_prefix
