import SectorLisp.X86.KeyboardWholeBodyKernelCheck
import SectorLisp.X86.ContextualFirmwareKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardFirstBoundary
open FirmwareBoundaryDraft FirmwareKeyboardWholeBody
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open ContextualFirmwareDesignDraft

/-- A finite actual CPU path reaching a boundary supplies its first boundary
firstBody and the remaining actual suffix. No boundary run is an input. -/
theorem first_prefix_exists {halt : State → Prop} {n : Nat} {before out : State}
    (run : ArchitectureCore.Steps n before out) (stopped : halt out) :
    ∃ count middle, count≤n ∧ FirmwareUntil halt count before middle ∧
      ArchitectureCore.Steps (n-count) middle out := by
  induction run with
  | zero before => exact ⟨0,before,Nat.le_refl _,.zero _ stopped,.zero _⟩
  | @succ n before next out step tail ih =>
    by_cases here : halt before
    · exact ⟨0,before,Nat.zero_le _,.zero _ here,by simpa using ArchitectureCore.Steps.succ step tail⟩
    · obtain ⟨count,middle,bound,firstBody,suffix⟩:=ih stopped
      refine ⟨count+1,middle,by omega,.succ here step firstBody,?_⟩
      simpa only [Nat.add_sub_add_right] using suffix

/-- The actual handler has a nonempty first outer-IRET body within25 steps.
All steps and the stop are constructed; service/queue/ABI and original main
availability still need independent proofs. The actual suffix to IP47 is retained. -/
theorem first_body_exists {entered : State} (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment) (ss : entered.segments .ss=0x7c0)
    (entry : entered.ip=0) (forward : entered.flags.direction=false)
    (stack : (entered.regs .sp).toNat+2<65536) :
    ∃ count exited final, 0<count ∧ count≤25 ∧ FirstIretFirmwareBody count entered exited ∧
      ArchitectureCore.Steps (25-count) exited final ∧ final.ip=47 := by
  obtain ⟨final,run,ip,code,decoded,sp,sameSS⟩:=body_exists loaded cs ss entry forward stack
  have stop : OuterIretBoundary entered final := ⟨sameSS,sp,decoded⟩
  obtain ⟨count,exited,bound,firstBody,suffix⟩:=first_prefix_exists run stop
  have positive : 0<count := by
    by_cases zero : count=0
    · subst count
      cases firstBody with
      | zero st stopped =>
        have first:=handler_site_decode loaded cs .inc_sp_0 entry
        have impossible:=first.symm.trans stopped.2.2
        cases impossible
    · omega
  exact ⟨count,exited,final,positive,bound,firstBody,suffix,ip⟩

end SectorLisp.X86.FirmwareKeyboardFirstBoundary
#print axioms SectorLisp.X86.FirmwareKeyboardFirstBoundary.first_prefix_exists
#print axioms SectorLisp.X86.FirmwareKeyboardFirstBoundary.first_body_exists
