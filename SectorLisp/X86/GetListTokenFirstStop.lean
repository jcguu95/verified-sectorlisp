import SectorLisp.X86.GetListTokenEntryResources
import SectorLisp.X86.GetTokenProcedureFirstStopForward

namespace SectorLisp.X86
set_option autoImplicit false

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- From GetList's proven actual CALL inputs, construct GetToken's finite
first-stop scan and real suffix. The retained scan boundary allows arbitrary
run frame/classification lemmas to apply to this same constructed run.
All caller-visible CPU/token/cache/BIOS facts remain in the conclusion. -/
theorem get_list_token_first_stop_forward {semantic : AssemblyLisp.EvalState}
    {before : State} {world : BiosWorld} {finish : Nat}
    {records : List (Nat × List Byte)} {result : TokenScanResult}
    (prepared : GetListTokenEntryPost semantic before (getListTokenCall before) records finish world)
    (supply : TokenScanFirmwareSupply (32768+4*semantic.data.next) records finish)
    (room : 32768+4*semantic.data.next+world.keys.length+1<65536)
    (observed : scanToken (readByteReg before .dl) [] world.keys=some result) :
    ∃ count stopped after events,
      BiosExecutionUntil (fun state => state.ip=118) count (getListTokenCall before) stopped world after events ∧
      ArchitectureCore.Steps 3 stopped (getTokenReturn stopped) ∧
      ArchitectureCore.Steps (1+count+3) before (getTokenReturn stopped) ∧
      BiosExecution (1+count+3) before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic (getListTokenCall before) stopped (getTokenReturn stopped)
        after (32768+4*semantic.data.next) records finish result ∧
      (getTokenReturn stopped).ip=291 ∧ (getTokenReturn stopped).regs .sp=before.regs .sp ∧
      0<result.token.length ∧ world.keys[result.consumed-1]?=some result.cache := by
  have callObserved : scanToken (readByteReg (getListTokenCall before) .dl) [] world.keys=some result := by
    rw [prepared.pending]
    exact observed
  obtain ⟨count,stopped,after,events,scanRun,suffixRun,steps,bios,post,nonempty,lastKey⟩ :=
    get_token_procedure_first_stop_forward supply prepared.representation prepared.symbols prepared.code
      prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero callObserved
  have fullRun : BiosExecution (1+count+3) before (getTokenReturn stopped) world after events := by
    simpa only [Nat.add_assoc,List.nil_append] using bios_execution_append prepared.bios bios
  have returnedIp : (getTokenReturn stopped).ip=291 := post.returned.trans prepared.caller
  have stackCancel : (before.regs .sp-2)+2=before.regs .sp := by
    apply BitVec.eq_of_toNat_eq
    have bounded := (before.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have returnedStack : (getTokenReturn stopped).regs .sp=before.regs .sp := by
    rw [post.stack,(get_list_token_call_registers before).1]
    exact stackCancel
  exact ⟨count,stopped,after,events,scanRun,suffixRun,bios_execution_steps fullRun,fullRun,
    post,returnedIp,returnedStack,nonempty,lastKey⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_token_first_stop_forward
