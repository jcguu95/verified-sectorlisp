import SectorLisp.X86.GetTokenLoopDispatchPrefix
import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Full real repeat88→98 append/no-append is a guarded prefix. Every
actual IP discharges the first-stop guard; the chosen XOR AF remains the
allowed instruction choice. Complete token/heap/symbol/caller resources
are derived by the same actual instruction leaves, without BIOS outputs. -/
theorem get_token_loop_append_prefix {semantic : AssemblyLisp.EvalState} {before : State}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) (tokenLoopPrefixCount (readByteReg before .dl))
      before (tokenLoopPrefixState auxiliary before) world world [] ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish := by
  have full := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
    (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss auxiliary world
  refine ⟨?_,full.2.2.1,full.2.2.2⟩
  have dispatch := get_token_loop_dispatch_prefix ready.code entry world
  have frame := dispatch.2.2
  by_cases space : (readByteReg before .dl).toNat≤32
  · have zeroIp : (getTokenLoopSkip before).ip=96 := by simpa only [if_pos space] using frame.entry
    have zero := get_token_cpu_prefix dispatch.2.1 .zero zeroIp (by decide) auxiliary world
    change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenLoopSkip before)
      (getTokenLoopKeyboard auxiliary before) world world [] at zero
    have combined := bios_prefix_append dispatch.1 zero
    simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_pos space,List.nil_append] using combined
  · have storeIp : (getTokenLoopSkip before).ip=94 := by simpa only [if_neg space] using frame.entry
    have middleCs := (congrFun frame.segments .cs).trans ready.cs
    have middleEs := (congrFun frame.segments .es).trans ready.es
    have high : 32768≤((getTokenLoopSkip before).regs .di).toNat := by
      rw [frame.registers .di (by decide)]
      have bound := ready.heapSeparate
      omega
    have storeRun := get_token_store_execution dispatch.2.1 storeIp (frame.direction.trans ready.forward) world
    have storePost := storeRun.2.2.1
    have storeCode := get_token_store_code dispatch.2.1 middleCs middleEs (by omega)
    have store := get_token_cpu_prefix dispatch.2.1 .store storeIp (by decide) false world
    change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenLoopSkip before)
      (getTokenStore (getTokenLoopSkip before)) world world [] at store
    have exchange := get_token_cpu_prefix storeCode .exchange storePost.entry (by decide) false world
    change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenStore (getTokenLoopSkip before))
      (getTokenExchange (getTokenLoopSkip before)) world world [] at exchange
    have exchangeIp : (getTokenExchange (getTokenLoopSkip before)).ip=96 := by
      change (getTokenStore (getTokenLoopSkip before)).ip+1=96
      rw [storePost.entry]
      rfl
    have exchangeCode : RuntimeCodeLoaded (getTokenExchange (getTokenLoopSkip before)) := storeCode
    have zero := get_token_cpu_prefix exchangeCode .zero exchangeIp (by decide) auxiliary world
    change BiosExecutionPrefix (fun state => state.ip=118) 1 (getTokenExchange (getTokenLoopSkip before))
      (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) world world [] at zero
    have combined := bios_prefix_append dispatch.1 (bios_prefix_append store (bios_prefix_append exchange zero))
    simpa only [tokenLoopPrefixCount,tokenLoopPrefixState,if_neg space,List.nil_append] using combined

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_append_prefix
