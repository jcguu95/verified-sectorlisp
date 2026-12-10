import SectorLisp.X86.GetObjectCallerDepth
import SectorLisp.X86.GetTokenCallerKeyboard
import SectorLisp.X86.GetTokenEchoFrames

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Actual100 MOVBPAX/CALL102 extraction before118 or caller return.
The same trace supplies the called state149 and tail; actual internal SP
proves both steps must occur without assuming the scanner endpoint.
The cache update, full heap/atomic/token/table and return105 are derived. -/
theorem get_token_caller_until_echo_prelude {semantic : AssemblyLisp.EvalState}
    {original st out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (scanRep : SymbolScanRep st 0 records finish) (high : 32768≤scratch)
    (code : RuntimeCodeLoaded st) (entry : st.ip=100)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) → symbol+3<(st.regs .sp).toNat-8)
    (tableSeparate : finish<(st.regs .sp).toNat-8) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) 2 st (getTokenEchoCall st) world world [] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (getTokenEchoCall st) out world after events ∧
      EvalMemoryRep (getTokenEchoState semantic st) (getTokenEchoCall st) ∧
      TokenPrefixRep (getTokenEchoCall st) scratch token ∧ SymbolScanRep (getTokenEchoCall st) 0 records finish ∧
      RuntimeCodeLoaded (getTokenEchoCall st) ∧ (getTokenEchoCall st).ip=149 ∧
      (getTokenEchoCall st).regs .sp=original.regs .sp-4 ∧
      loadWord (getTokenEchoCall st) .ss ((getTokenEchoCall st).regs .sp)=105 := by
  have cacheCode : RuntimeCodeLoaded (getTokenCache st) := code
  have cacheIp : (getTokenCache st).ip=102 := by change st.ip+2=102; rw [entry]; rfl
  have cacheStack : (getTokenCache st).regs .sp=original.regs .sp-2 := stack
  obtain ⟨cacheAux,cacheCount,cacheEqual,cacheTail⟩ := get_token_until_cpu_head code .cache entry
    (get_object_internal_marker_count (depth := 2) entry (by decide) (by decide) stack run) run
  have cacheFixed : RuntimeCore.execute cacheAux (getTokenSiteInstruction .cache) 2 st=getTokenCache st := rfl
  simp only [getTokenSiteLength] at cacheTail
  rw [cacheFixed] at cacheTail
  obtain ⟨callAux,remaining,callEqual,tail⟩ := get_token_until_cpu_head cacheCode .echo cacheIp
    (get_object_internal_marker_count (depth := 2) cacheIp (by decide) (by decide) cacheStack cacheTail) cacheTail
  have callFixed : RuntimeCore.execute callAux (getTokenSiteInstruction .echo) 3 (getTokenCache st)=getTokenEchoCall st := rfl
  simp only [getTokenSiteLength] at tail
  rw [callFixed] at tail
  have entered := get_token_echo_prelude_execution rep.heap code entry cs ss (by omega) upper world
  have represented := get_token_echo_eval_memory rep code entry cs ss (by omega) upper
    (by intro symbol car cdr defined; have extent := fields symbol car cdr defined; omega)
  have keptPrefix := get_token_echo_prefix prefixRep entry rep.heap.ds ss (by omega) upper high
  have symbols := get_token_echo_symbol_scan scanRep entry rep.heap.ds ss (by omega) upper (by omega)
  have echoStack : (getTokenEchoCall st).regs .sp=original.regs .sp-4 := by
    rw [(get_token_echo_registers st).1,stack]
    change original.regs .sp-BitVec.ofNat 16 2-BitVec.ofNat 16 2=original.regs .sp-BitVec.ofNat 16 4
    apply BitVec.eq_of_toNat_eq
    have bound := (original.regs .sp).isLt
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have cacheStep : RuntimeCore.Step st (getTokenCache st) := ⟨false,get_token_site_step code .cache entry false⟩
  have callStep : RuntimeCore.Step (getTokenCache st) (getTokenEchoCall st) :=
    ⟨false,get_token_site_step cacheCode .echo cacheIp false⟩
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) 2 st (getTokenEchoCall st) world world [] :=
    .cpu (get_object_internal_marker_active (depth := 2) entry (by decide) (by decide) stack) cacheStep
      (.cpu (get_object_internal_marker_active (depth := 2) cacheIp (by decide) (by decide) cacheStack) callStep (.zero _ _))
  exact ⟨remaining,by omega,prefixRun,tail,represented,keptPrefix,symbols,entered.2.2.2.1,
    entered.2.2.2.2.1,echoStack,get_token_echo_return_word entry⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_echo_prelude
