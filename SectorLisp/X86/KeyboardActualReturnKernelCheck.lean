import SectorLisp.X86.KeyboardBodyReturnFrameKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardActualReturn
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardBodyReturnFrame
open FirmwareKeyboardPhase FirmwareKeyboardBootFrame FirmwareKeyboardSiteFrame
open ContextualFirmwareDesignDraft FirmwareBoundaryDraft

private theorem append_steps {n k : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps k middle out) :
    ArchitectureCore.Steps (n+k) before out := by
  induction first with
  | zero => simpa using second
  | succ step tail ih => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using ArchitectureCore.Steps.succ step (ih second)

/-- A complete actual handler body and IRET. CS/FLAGS and restored DS are
read from the real preserved entry stack; no service or callee run is assumed. -/
theorem actual_return {entered : State} (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment) (ss : entered.segments .ss=0x7c0)
    (entry : entered.ip=0) (forward : entered.flags.direction=false)
    (stack : (entered.regs .sp).toNat+5<65536) :
    ∃ body out, FirstIretFirmwareBody 25 entered body ∧
      ArchitectureCore.Steps 26 entered out ∧ ArchitectureCore.Step body out ∧
      out.ip=100 ∧ out.regs .sp=entered.regs .sp+6 ∧
      (∀ reg,reg≠.ax → reg≠.sp → out.regs reg=entered.regs reg) ∧
      out.segments .cs=read16 entered.memory (physical 0x7c0 (entered.regs .sp+2)) ∧
      out.segments .ds=read16 entered.memory (physical 0x7c0 (entered.regs .sp+2)) ∧
      out.segments .ss=entered.segments .ss ∧ out.segments .es=entered.segments .es ∧
      out.flags=flagsOfWord (read16 entered.memory (physical 0x7c0 (entered.regs .sp+4))) ∧
      out.regs .ax=read16 out.memory (physical keyboardSegment 260) ∧
      BootFrame (entered.regs .sp) entered.memory out.memory := by
  obtain ⟨body,run,ip,code,decoded,sp,ss',frame,si,ram,returnIp,ds,key,keyOrigin⟩:=
    body_return_frame_exists loaded cs ss entry forward stack
  have actual:=ArchitectureCore.iret_step decoded
  have bodySs:=ss'.trans ss
  have savedCs:=saved_word ram 2 (by decide) (by decide) stack
  have savedFlags:=saved_word ram 4 (by decide) (by decide) stack
  refine ⟨body,iretData body,run.first_body ⟨ss',sp,decoded⟩,
    append_steps run.cpu (.succ actual (.zero _)),actual,?_,?_,?_,?_,ds,ss',?_,?_,key,ram⟩
  · change read16 body.memory (physical (body.segments .ss) (body.regs .sp))=100
    rw [bodySs,sp];exact returnIp
  · change body.regs .sp+6=entered.regs .sp+6;rw [sp]
  · intro reg ax notSp
    change (if reg=.sp then _ else body.regs reg)=entered.regs reg
    rw [if_neg notSp]
    by_cases isSi : reg=.si
    · subst reg;exact si
    · exact frame.1 reg ax isSi notSp
  · change read16 body.memory (physical (body.segments .ss) (body.regs .sp+2))=_
    rw [bodySs,sp];exact savedCs
  · exact frame.2.1 .es (by decide)
  · change flagsOfWord (read16 body.memory (physical (body.segments .ss) (body.regs .sp+4)))=_
    rw [bodySs,sp]
    exact congrArg flagsOfWord savedFlags

end SectorLisp.X86.FirmwareKeyboardActualReturn
#print axioms SectorLisp.X86.FirmwareKeyboardActualReturn.actual_return
