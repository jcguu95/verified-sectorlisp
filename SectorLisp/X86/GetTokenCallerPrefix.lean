import SectorLisp.X86.GetTokenCallerDispatch
import SectorLisp.X86.GetTokenLoopResources

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem prefix_marker_active {original st : State} {offset : Word}
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2) :
    ¬getObjectScanOrCaller original st := by
  intro hit
  rcases hit with ip | caller
  · exact apart (entry.symm.trans ip)
  · exact intern_caller_saved_stack_active stack caller

private theorem prefix_marker_count {original st out : State} {offset : Word} {count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (entry : st.ip=offset) (apart : offset≠118) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact prefix_marker_active entry apart stack stopped

/-- Actual88→98 append/no-append extraction before a READ caller return.
Local decoded IPs and SPorig−2 replace the successful endpoint118 premise.
The real XOR auxiliary choice comes from this same trace, whose remaining
CPU/BIOS tail is preserved with the full heap/token/table/caller prefix post. -/
theorem get_token_caller_until_prefix {semantic : AssemblyLisp.EvalState} {original before out : State}
    {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish allowance : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (ready : TokenLoopReady semantic before scratch token records finish allowance)
    (entry : before.ip=88) (stack : before.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=tokenLoopPrefixCount (readByteReg before .dl)+remaining ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (tokenLoopPrefixState auxiliary before) out world after events ∧
      RuntimeCodeLoaded (tokenLoopPrefixState auxiliary before) ∧
      TokenLoopPrefixPost semantic before (tokenLoopPrefixState auxiliary before) scratch token records finish := by
  obtain ⟨middleCount,countEqual,dispatchPrefix,tail,middleCode,frame⟩ := get_token_caller_until_dispatch ready.code entry stack run
  have middleStack : (getTokenLoopSkip before).regs .sp=original.regs .sp-2 :=
    (frame.registers .sp (by decide)).trans stack
  have represented := get_token_loop_prefix_execution ready.representation ready.prefix ready.symbols ready.destination
    (token_loop_ready_room ready) ready.heapSeparate ready.code entry ready.forward ready.cs ready.es ready.ss
  by_cases space : (readByteReg before .dl).toNat≤32
  · have middleIp : (getTokenLoopSkip before).ip=96 := by simpa only [if_pos space] using frame.entry
    obtain ⟨auxiliary,remaining,zeroEqual,remainingTail⟩ := get_token_until_cpu_head middleCode .zero middleIp
      (prefix_marker_count middleIp (by decide) middleStack tail) tail
    simp only [getTokenSiteLength] at remainingTail
    change BiosExecutionUntil (getObjectScanOrCaller original) remaining (getTokenLoopKeyboard auxiliary before) out world after events at remainingTail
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
    have storeStack : (getTokenStore (getTokenLoopSkip before)).regs .sp=original.regs .sp-2 :=
      (storePost.registers .sp (by decide)).trans middleStack
    have storeCode := get_token_store_code middleCode middleCs middleEs (by omega)
    obtain ⟨storeAux,storeCount,storeEqual,storeTail⟩ := get_token_until_cpu_head middleCode .store middleIp
      (prefix_marker_count middleIp (by decide) middleStack tail) tail
    have storeFixed : RuntimeCore.execute storeAux (getTokenSiteInstruction .store) 1 (getTokenLoopSkip before)=
        getTokenStore (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at storeTail
    rw [storeFixed] at storeTail
    obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := get_token_until_cpu_head storeCode .exchange storePost.entry
      (prefix_marker_count storePost.entry (by decide) storeStack storeTail) storeTail
    have exchangeFixed : RuntimeCore.execute exchangeAux (getTokenSiteInstruction .exchange) 1 (getTokenStore (getTokenLoopSkip before))=
        getTokenExchange (getTokenLoopSkip before) := rfl
    simp only [getTokenSiteLength] at exchangeTail
    rw [exchangeFixed] at exchangeTail
    have exchangeCode : RuntimeCodeLoaded (getTokenExchange (getTokenLoopSkip before)) := storeCode
    have exchangeIp : (getTokenExchange (getTokenLoopSkip before)).ip=96 := by
      change (getTokenStore (getTokenLoopSkip before)).ip+1=96
      rw [storePost.entry]
      rfl
    have exchangeStack : (getTokenExchange (getTokenLoopSkip before)).regs .sp=original.regs .sp-2 := storeStack
    obtain ⟨auxiliary,remaining,zeroEqual,remainingTail⟩ := get_token_until_cpu_head exchangeCode .zero exchangeIp
      (prefix_marker_count exchangeIp (by decide) exchangeStack exchangeTail) exchangeTail
    simp only [getTokenSiteLength] at remainingTail
    change BiosExecutionUntil (getObjectScanOrCaller original) remaining (getTokenStoredKeyboard auxiliary (getTokenLoopSkip before)) out world after events at remainingTail
    have full := represented auxiliary world
    refine ⟨auxiliary,remaining,?_,?_,full.2.2.1,full.2.2.2⟩
    · simp only [tokenLoopPrefixCount,if_neg space]
      omega
    · simpa only [tokenLoopPrefixState,if_neg space] using remainingTail

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_prefix
