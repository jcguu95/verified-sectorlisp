import SectorLisp.X86.InterpreterCpuPrefix
import SectorLisp.X86.PutCharReturn
import SectorLisp.X86.PutLf

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Actual153 CMP/155 JE is a first-stop-guarded interpreter prefix. -/
theorem put_char_dispatch_prefix {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=153) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 2 before (putCharDispatch before) world world [] ∧
      RuntimeCodeLoaded (putCharDispatch before) ∧ PutCharDispatchPost before (putCharDispatch before) := by
  have compareIp : (putCharCompare before).ip=155 := by change before.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare before) := code
  have first := put_char_cpu_prefix code .compare entry (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (putCharCompare before) world world [] at first
  have second := put_char_cpu_prefix compareCode .branch compareIp (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 (putCharCompare before) (putCharDispatch before) world world [] at second
  have full := put_char_dispatch_execution code entry world
  exact ⟨by simpa only [List.nil_append] using bios_prefix_append first second,full.2.2.1,full.2.2.2.1⟩

/-- The real nonCR suffix includes actual XCHG and RET. No caller IP or
returned AX is supplied; the existing instruction theorem derives them. -/
theorem put_char_return_prefix {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=153) (notCr : readByteReg before .al≠BitVec.ofNat 8 13) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 4 before (putCharReturn before) world world [] ∧
      RuntimeCodeLoaded (putCharReturn before) ∧ PutCharReturnPost before (putCharReturn before) := by
  have dispatch := put_char_dispatch_prefix code entry world
  have exchangeIp : (putCharDispatch before).ip=157 := by simpa only [if_neg notCr] using dispatch.2.2.entry
  have exchange := put_char_cpu_prefix dispatch.2.1 .exchange exchangeIp (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 (putCharDispatch before) (putCharExchange before) world world [] at exchange
  have retIp : (putCharExchange before).ip=158 := by change (putCharDispatch before).ip+1=158; rw [exchangeIp]; rfl
  have retCode : RuntimeCodeLoaded (putCharExchange before) := dispatch.2.1
  have returned := put_char_cpu_prefix retCode .returned retIp (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 (putCharExchange before) (putCharReturn before) world world [] at returned
  have full := put_char_return_execution code entry notCr world
  exact ⟨by simpa only [List.nil_append] using bios_prefix_append dispatch.1 (bios_prefix_append exchange returned),full.2.2.1,full.2.2.2.1⟩

/-- The actual147 XOR AL,7 preserves its allowed AF choice, reaches149,
and remains before the GetToken stopping boundary. -/
theorem put_char_lf_prefix {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=147) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 1 before (putLfState auxiliary before) world world [] ∧
      (putLfState auxiliary before).ip=149 ∧ RuntimeCodeLoaded (putLfState auxiliary before) := by
  have prefixRun := put_char_cpu_prefix code .lf entry (by decide) auxiliary world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (putLfState auxiliary before) world world [] at prefixRun
  have full := (put_lf_execution code entry world).1 auxiliary
  exact ⟨prefixRun,full.2.2.1,full.2.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_dispatch_prefix
#print axioms SectorLisp.X86.put_char_return_prefix
#print axioms SectorLisp.X86.put_char_lf_prefix
