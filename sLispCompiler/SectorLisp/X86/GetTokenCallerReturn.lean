import SectorLisp.X86.BiosExecutionPrefix
import SectorLisp.X86.GetTokenReturn
import SectorLisp.X86.GetTokenUntilHeads
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- From the SAME complete READ caller-return tail at118, extract the real
MOV[DI],BH / XCHG AX,SI / RET suffix. Actual saved-stack guards force all
three instructions; no suffix budget or successful return is supplied.
The original guarded execution tail, BIOS world and events are retained. -/
theorem get_token_caller_until_return {semantic : AssemblyLisp.EvalState}
    {original st out : State} {scratch count : Nat} {token : List Byte}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (zero : readByteReg st .bh=0) (code : RuntimeCodeLoaded st) (entry : st.ip=118)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (high : 32768+4*semantic.data.next≤(st.regs .di).toNat)
    (upper : (st.regs .sp).toNat+1<32768)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      BiosExecutionPrefix (internCallerBoundary original) 3 st (getTokenReturn st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (getTokenReturn st) out world after events ∧
      ArchitectureCore.Steps 3 st (getTokenReturn st) ∧
      GetTokenReturnPost semantic st (getTokenReturn st) scratch token ∧
      (getTokenReturn st).regs .sp=original.regs .sp ∧
      ¬internCallerBoundary original (getTokenReturn st) := by
  have active := intern_caller_saved_stack_active stack
  obtain ⟨firstAux,firstCount,firstCost,firstTail⟩ := get_token_until_cpu_head code .terminate entry
    (intern_caller_run_nonempty active run) run
  have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .terminate) 2 st=getTokenTerminate st := rfl
  simp only [getTokenSiteLength] at firstTail
  rw [firstFixed] at firstTail
  have termPost := (get_token_terminate_execution code entry world).2.2.1
  have termCode := get_token_terminate_code code cs rep.heap.ds (by omega)
  have termStack : (getTokenTerminate st).regs .sp=original.regs .sp-2 :=
    (congrFun termPost.registers .sp).trans stack
  have termActive := intern_caller_saved_stack_active termStack
  obtain ⟨secondAux,secondCount,secondCost,secondTail⟩ := get_token_until_cpu_head termCode .restore termPost.entry
    (intern_caller_run_nonempty termActive firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .restore) 1 (getTokenTerminate st)=getTokenRestore st := rfl
  simp only [getTokenSiteLength] at secondTail
  rw [secondFixed] at secondTail
  have restoreCode : RuntimeCodeLoaded (getTokenRestore st) := termCode
  have restoreEntry : (getTokenRestore st).ip=121 := by
    change (getTokenTerminate st).ip+1=121
    rw [termPost.entry]
    rfl
  have restoreStack : (getTokenRestore st).regs .sp=original.regs .sp-2 := termStack
  have restoreActive := intern_caller_saved_stack_active restoreStack
  obtain ⟨thirdAux,remaining,thirdCost,tail⟩ := get_token_until_cpu_head restoreCode .returned restoreEntry
    (intern_caller_run_nonempty restoreActive secondTail) secondTail
  have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .returned) 1 (getTokenRestore st)=getTokenReturn st := rfl
  simp only [getTokenSiteLength] at tail
  rw [thirdFixed] at tail
  have first : RuntimeCore.Step st (getTokenTerminate st) :=
    ⟨false,get_token_site_step code .terminate entry false⟩
  have second : RuntimeCore.Step (getTokenTerminate st) (getTokenRestore st) :=
    ⟨false,get_token_site_step termCode .restore termPost.entry false⟩
  have third : RuntimeCore.Step (getTokenRestore st) (getTokenReturn st) :=
    ⟨false,get_token_site_step restoreCode .returned restoreEntry false⟩
  have guarded : BiosExecutionPrefix (internCallerBoundary original) 3 st (getTokenReturn st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append (bios_prefix_cpu_one active first world)
      (bios_prefix_append (bios_prefix_cpu_one termActive second world) (bios_prefix_cpu_one restoreActive third world))
  have full := get_token_return_execution rep prefixRep destination zero code entry cs ss high upper world
  have returnedStack : (getTokenReturn st).regs .sp=original.regs .sp := by
    rw [full.2.2.1.stack,stack]
    exact intern_saved_stack_pop (original.regs .sp)
  exact ⟨remaining,by omega,guarded,tail,full.1,full.2.2.1,returnedStack,
    intern_caller_same_stack_active returnedStack⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_return
