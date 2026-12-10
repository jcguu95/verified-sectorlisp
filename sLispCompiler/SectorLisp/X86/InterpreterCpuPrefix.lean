import SectorLisp.X86.BiosExecutionPrefix
import SectorLisp.X86.GetTokenSites
import SectorLisp.X86.PutCharTraceHeads

namespace SectorLisp.X86

/-- Actual pinned GetToken instructions before118 yield guarded prefixes.
Allowed XOR AF remains explicit; the guard follows from the actual site IP. -/
theorem get_token_cpu_prefix {before : State} (code : RuntimeCodeLoaded before) (site : GetTokenSite)
    (entry : before.ip=BitVec.ofNat 16 (getTokenSiteOffset site))
    (apart : BitVec.ofNat 16 (getTokenSiteOffset site)≠118) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 1 before
      (RuntimeCore.execute auxiliary (getTokenSiteInstruction site) (getTokenSiteLength site) before) world world [] := by
  apply bios_prefix_cpu_one ?_ ⟨auxiliary,get_token_site_step code site entry auxiliary⟩ world
  intro stopped
  rw [entry] at stopped
  exact apart stopped

/-- The real PutChar decoder supplies the CPU step, with no selected
interpreter output. Its actual site IP discharges the first-stop guard. -/
theorem put_char_cpu_prefix {before : State} (code : RuntimeCodeLoaded before) (site : PutCharSite)
    (entry : before.ip=BitVec.ofNat 16 (putCharSiteOffset site))
    (apart : BitVec.ofNat 16 (putCharSiteOffset site)≠118) (auxiliary : Bool) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 1 before
      (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) before) world world [] := by
  have decoded := put_char_trace_decode code site entry
  have step : RuntimeCore.Step before
      (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) before) := by
    refine ⟨auxiliary,?_⟩
    simp [RuntimeCore.stepWithAuxiliary,decoded]
  apply bios_prefix_cpu_one ?_ step world
  intro stopped
  rw [entry] at stopped
  exact apart stopped

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_cpu_prefix
#print axioms SectorLisp.X86.put_char_cpu_prefix
