import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- REPE modifies only CX/SI/DI among word registers, regardless of whether
bytes match or which repetition fails. This includes its caller SP frame. -/
theorem intern_repe_register_frame (count : Nat) (st : State) (reg : Reg)
    (notSi : reg≠.si) (notDi : reg≠.di) (notCx : reg≠.cx) :
    (repeCmpsbLoop count st).regs reg=st.regs reg := by
  induction count generalizing st with
  | zero => rfl
  | succ count ih =>
    let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
    have registers : compared.regs reg=st.regs reg := by
      simp [compared,cmpsbData,setReg,setFlags,notSi,notDi,notCx]
    have action : repeCmpsbLoop (count+1) st=
        if compared.flags.zero then repeCmpsbLoop count compared else compared := rfl
    by_cases equal : compared.flags.zero=true
    · rw [action,if_pos equal]
      exact (ih compared).trans registers
    · rw [action,if_neg equal]
      exact registers

/-- Extract the real REPE207 action from the same arbitrary caller-return
execution. No matching flag, chosen string length or successful comparison
post is an input premise. The guarded prefix and original tail are retained. -/
theorem intern_compare_caller_head {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      BiosExecutionPrefix (internCallerBoundary original) 1 st
        (FullCore.execute .repeCmpsb 2 st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining
        (FullCore.execute .repeCmpsb 2 st) out world after events ∧
      (FullCore.execute .repeCmpsb 2 st).ip=209 ∧
      (FullCore.execute .repeCmpsb 2 st).regs .sp=st.regs .sp ∧
      (FullCore.execute .repeCmpsb 2 st).memory=st.memory ∧
      (FullCore.execute .repeCmpsb 2 st).segments=st.segments := by
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .compareName entry
    (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining
    (FullCore.execute .repeCmpsb 2 st) out world after events at tail
  have actual : RuntimeCore.Step st (FullCore.execute .repeCmpsb 2 st) :=
    ⟨auxiliary,intern_site_step code .compareName entry auxiliary⟩
  have nextEntry : (FullCore.execute .repeCmpsb 2 st).ip=209 := by
    change st.ip+2=209
    rw [entry]
    rfl
  have nextStack : (FullCore.execute .repeCmpsb 2 st).regs .sp=st.regs .sp :=
    intern_repe_register_frame (st.regs .cx).toNat st .sp (by decide) (by decide) (by decide)
  have frame := repeCmpsbLoop_frame (st.regs .cx).toNat st
  exact ⟨remaining,equal,bios_prefix_cpu_one active actual world,tail,nextEntry,nextStack,frame.1,frame.2.1⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_repe_register_frame
#print axioms SectorLisp.X86.intern_compare_caller_head
