import SectorLisp.X86.GetTokenScanFinish
import SectorLisp.X86.TokenScanTailSemantics

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- From actual repeat entry88, a finite semantic scan plus independent
finite BIOS supply yields a complete machine return and NUL-terminated token.
Original BH0 is propagated by the derived BX frame, never assumed as a
successful scan output. The return word is read from the original real stack.
Initial86 setup and inversion of arbitrary admitted runs remain separate. -/
theorem get_token_scan_return_forward {semantic : AssemblyLisp.EvalState} {before : State} {world : BiosWorld}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    {keys : List BiosKey} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply scratch records finish)
    (ready : TokenLoopReady semantic before scratch token records finish keys.length)
    (input : world.keys=keys) (entry : before.ip=88) (zero : readByteReg before .bh=0)
    (observed : scanToken (readByteReg before .dl) token keys=some result) :
    ∃ count stopped after events, ArchitectureCore.Steps count before (getTokenReturn stopped) ∧
      BiosExecution count before (getTokenReturn stopped) world after events ∧
      GetTokenScanReturnPost semantic before stopped (getTokenReturn stopped) after scratch records finish result ∧
      0<result.token.length ∧ keys[result.consumed-1]?=some result.cache := by
  obtain ⟨count,stopped,after,events,steps,bios,scan⟩ := get_token_scan_forward supply ready input entry observed
  have zeroStopped : readByteReg stopped .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true]
    rw [scan.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact zero
  have suffix := get_token_scan_finish_execution scan zeroStopped
  have run : BiosExecution (count+3) before (getTokenReturn stopped) world after events := by
    simpa only [List.append_nil] using bios_execution_append bios suffix.2.1
  exact ⟨count+3,stopped,after,events,bios_execution_steps run,run,suffix.2.2,
    scan_token_nonempty observed,scan_token_last_key observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_scan_return_forward
