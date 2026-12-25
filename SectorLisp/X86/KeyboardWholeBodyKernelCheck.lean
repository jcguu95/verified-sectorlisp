import SectorLisp.X86.KeyboardInputReadPipelineKernelCheck
import SectorLisp.X86.KeyboardExitKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardWholeBody
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPushPopDraft
open FirmwareKeyboardSaveCursorDraft FirmwareKeyboardTwoStepDraft
open FirmwareKeyboardInputReadPipeline FirmwareKeyboardPrivateDsAfterKey
open FirmwareKeyboardRestoreSi FirmwareKeyboardReturnWord FirmwareKeyboardExit

private theorem append_steps {n k : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps k middle out) :
    ArchitectureCore.Steps (n+k) before out := by
  induction first with
  | zero before => simpa using second
  | succ step tail ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ step (ih second)

private theorem committed_ds (before : State) (cs : before.segments .cs=keyboardSegment) :
    (committedKey before).segments .ds=keyboardSegment := by
  change loadWord (pushCsState false (loadedKey before)) .ss
    ((pushCsState false (loadedKey before)).regs .sp)=keyboardSegment
  have keyCs : (loadedKey before).segments .cs=keyboardSegment := cs
  exact (push_cs_readback false (loadedKey before)).trans keyCs

set_option maxHeartbeats 1000000 in
/-- Construct all25 actual handler steps and the decoded IRET endpoint.
Intermediate states are obtained from proved instruction fragments. Full queue,
service, saved return frame and firmware ABI remain separate obligations. -/
theorem body_exists {entered : State} (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment) (ss : entered.segments .ss=0x7c0)
    (entry : entered.ip=0) (forward : entered.flags.direction=false)
    (stack : (entered.regs .sp).toNat+2<65536) :
    ∃ out, ArchitectureCore.Steps 25 entered out ∧ out.ip=47 ∧ HandlerCodeLoaded out.memory ∧
      ArchitectureCore.decode (fetch out)=some (.iret,1) ∧ out.regs .sp=entered.regs .sp ∧
      out.segments .ss=entered.segments .ss := by
  have four:=handler_four_actual (entered:=entered) loaded cs ss entry false false false false
  have first : ∃ out, ArchitectureCore.Steps 4 entered out ∧ out.ip=4 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=entered.regs .sp+2 ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment ∧ out.flags.direction=false := by
    exact ⟨_,four.1,four.2.1,four.2.2.2.2.2.2.2,four.2.2.1,
      (four.2.2.2.2.2.1 .cs (by decide)).trans cs,
      (four.2.2.2.2.2.1 .ss (by decide)).trans ss,four.2.2.2.2.1,
      four.2.2.2.2.2.2.1.trans forward⟩
  obtain ⟨s4,run4,ip4,code4,sp4,cs4,ss4,ds4,df4⟩:=first
  have six:=save_cursor_actual (before:=s4) code4 cs4 ds4 ip4
  have second : ∃ out, ArchitectureCore.Steps 2 s4 out ∧ out.ip=12 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s4.regs .sp ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.flags.direction=false := by
    exact ⟨_,six.cpu,six.entry,six.code,six.registers .sp (by decide),
      (congrFun six.segments .cs).trans cs4,(congrFun six.segments .ss).trans ss4,
      (congrArg Flags.direction six.flags).trans df4⟩
  obtain ⟨s6,run6,ip6,code6,sp6,cs6,ss6,df6⟩:=second
  have fourteen:=input_read_commit_actual (before:=s6) code6 cs6 ss6 ip6 df6
  have third : ∃ out, ArchitectureCore.Steps 8 s6 out ∧ out.ip=28 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s6.regs .sp ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment := by
    have cs' : (committedKey s6).segments .cs=keyboardSegment := cs6
    have ss' : (committedKey s6).segments .ss=0x7c0 := ss6
    exact ⟨_,fourteen.1,fourteen.2.1,fourteen.2.2.1,fourteen.2.2.2.2.2,cs',ss',committed_ds s6 cs6⟩
  obtain ⟨s14,run14,ip14,code14,sp14,cs14,ss14,ds14⟩:=third
  have sixteen:=restore_si_actual (before:=s14) code14 cs14 ds14 ip14
  have fourth : ∃ out, ArchitectureCore.Steps 2 s14 out ∧ out.ip=35 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s14.regs .sp ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment := by
    have sp' : (loadReturnIp s14).regs .sp=s14.regs .sp := rfl
    have cs' : (loadReturnIp s14).segments .cs=keyboardSegment := cs14
    have ss' : (loadReturnIp s14).segments .ss=0x7c0 := ss14
    have ds' : (loadReturnIp s14).segments .ds=keyboardSegment := ds14
    exact ⟨_,sixteen.1,sixteen.2.1,sixteen.2.2.1,sp',cs',ss',ds'⟩
  obtain ⟨s16,run16,ip16,code16,sp16,cs16,ss16,ds16⟩:=fourth
  have stack16 : s16.regs .sp=entered.regs .sp+2 := sp16.trans (sp14.trans (sp6.trans sp4))
  have noWrap : (entered.regs .sp+2).toNat=(entered.regs .sp).toNat+2 := by
    change ((entered.regs .sp).toNat+2)%65536=(entered.regs .sp).toNat+2
    exact Nat.mod_eq_of_lt stack
  have lower : 2≤(s16.regs .sp).toNat := by rw [stack16,noWrap];omega
  have eighteen:=push_restore_actual (before:=s16) code16 cs16 ds16 ss16 ip16 lower
  have fifth : ∃ out, ArchitectureCore.Steps 2 s16 out ∧ out.ip=40 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s16.regs .sp-2 ∧ out.segments .cs=keyboardSegment ∧ out.segments .ss=0x7c0 := by
    have cs' : (restoreKey s16).segments .cs=keyboardSegment := cs16
    have ss' : (restoreKey s16).segments .ss=0x7c0 := ss16
    exact ⟨_,eighteen.1,eighteen.2.1,eighteen.2.2.1,eighteen.2.2.2.2.2.1,cs',ss'⟩
  obtain ⟨s18,run18,ip18,code18,sp18,cs18,ss18⟩:=fifth
  have final:=exit_actual (before:=s18) code18 cs18 ip18
  refine ⟨_,append_steps (append_steps (append_steps (append_steps (append_steps run4 run6) run14) run16) run18)
    final.1,final.2.1,final.2.2.1,final.2.2.2.1,?_,?_⟩
  · rw [final.2.2.2.2.1,sp18,stack16]
    exact BitVec.add_sub_cancel _ _
  · have unchanged : (stage7 s18).segments .ss=s18.segments .ss := rfl
    exact unchanged.trans (ss18.trans ss.symm)

end SectorLisp.X86.FirmwareKeyboardWholeBody
#print axioms SectorLisp.X86.FirmwareKeyboardWholeBody.body_exists
