import SectorLisp.X86.GetTokenUntilDispatch
import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- A first-stop resource-valid trace88→118 necessarily contains the full real
append/no-append prefix88→98. The actual XOR AF comes from that trace;
remaining CPU/BIOS work is untouched. Token/heap/cache/table/caller frames
are attached to the extracted state using the proved instruction leaves.
No selected loop execution or successful token post is an input. -/
theorem get_token_until_prefix {semantic : AssemblyLisp.EvalState} {halt : State → Prop} {count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch finish allowance : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stop : out.ip=118) (run : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=tokenLoopPrefixCount (readByteReg before .dl)+remaining ∧
      BiosExecutionUntil halt remaining (tokenLoopPrefixState auxiliary before) out world after events ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish := by
  obtain ⟨middleCount,countEqual,tail,middleCode,frame⟩ := get_token_until_dispatch ready.code entry stop run
  have represented := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
    (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss
  by_cases space : (readByteReg before .dl).toNat≤32
  · have middleIp : (getTokenLoopSkip before).ip=96 := by simpa only [if_pos space] using frame.entry
    obtain ⟨auxiliary,remaining,zeroEqual,remainingTail⟩ := get_token_until_cpu_head middleCode .zero middleIp
      (token_until_before_stop middleIp (by decide) stop tail) tail
    simp only [getTokenSiteLength] at remainingTail
    change BiosExecutionUntil halt remaining (getTokenLoopKeyboard auxiliary before) out world after events at remainingTail
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2⟩
    · simp only [tokenLoopPrefixCount,if_pos space]
      omega
    · simpa only [tokenLoopPrefixState,if_pos space] using remainingTail
  · have middleIp : (getTokenLoopSkip before).ip=94 := by simpa only [if_neg space] using frame.entry
    have middleCs : (getTokenLoopSkip before).segments .cs=0x7c0 := (congrFun frame.segments .cs).trans ready.cs
    have middleEs : (getTokenLoopSkip before).segments .es=0x7c0 := (congrFun frame.segments .es).trans ready.es
    have middleHigh : 32768+4*semantic.data.next≤((getTokenLoopSkip before).regs .di).toNat := by
      rw [frame.registers .di (by decide)]
      exact ready.heapSeparate
    have store := get_token_store_execution middleCode middleIp (frame.direction.trans ready.forward) world
    have storePost := store.2.2.1
    have storeCode := get_token_store_code middleCode middleCs middleEs (by omega)
    obtain ⟨storeAux,storeCount,storeEqual,storeTail⟩ := get_token_until_cpu_head middleCode .store middleIp
      (token_until_before_stop middleIp (by decide) stop tail) tail
    have storeFixed : RuntimeCore.execute storeAux (getTokenSiteInstruction .store) 1 (getTokenLoopSkip before)=
        getTokenStore (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at storeTail
    rw [storeFixed] at storeTail
    obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := get_token_until_cpu_head storeCode .exchange storePost.entry
      (token_until_before_stop storePost.entry (by decide) stop storeTail) storeTail
    have exchangeFixed : RuntimeCore.execute exchangeAux (getTokenSiteInstruction .exchange) 1 (getTokenStore (getTokenLoopSkip before))=
        getTokenExchange (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at exchangeTail
    rw [exchangeFixed] at exchangeTail
    have exchangeCode : RuntimeCodeLoaded (getTokenExchange (getTokenLoopSkip before)) := storeCode
    have exchangeIp : (getTokenExchange (getTokenLoopSkip before)).ip=96 := by
      change (getTokenStore (getTokenLoopSkip before)).ip+1=96
      rw [storePost.entry]
      rfl
    obtain ⟨auxiliary,remaining,zeroEqual,remainingTail⟩ := get_token_until_cpu_head exchangeCode .zero exchangeIp
      (token_until_before_stop exchangeIp (by decide) stop exchangeTail) exchangeTail
    simp only [getTokenSiteLength] at remainingTail
    change BiosExecutionUntil halt remaining (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) out world after events at remainingTail
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2⟩
    · simp only [tokenLoopPrefixCount,if_neg space]
      omega
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingTail

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_prefix
