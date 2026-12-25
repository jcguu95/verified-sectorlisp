import SectorLisp.X86.KeyboardPhaseProtectedMemoryKernelCheck
import SectorLisp.X86.KeyboardPhaseSiteTraceKernelCheck
import SectorLisp.X86.KeyboardWholeBodyKernelCheck
import SectorLisp.X86.KeyboardInputPrivateMemoryKernelCheck
import SectorLisp.X86.KeyboardPhaseFrameKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardBodySiteTrace
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardSaveCursorDraft FirmwareKeyboardTwoStepDraft
open FirmwareKeyboardInputPrivateMemory FirmwareKeyboardCommitKey
open FirmwareKeyboardRestoreSi FirmwareKeyboardReturnWord FirmwareKeyboardExit
open FirmwareKeyboardPhase ContextualFirmwareDesignDraft FirmwareBoundaryDraft
open FirmwareKeyboardSiteProgress FirmwareKeyboardPushPopDraft FirmwareKeyboardSiteFrame FirmwareKeyboardBootFrame
open FirmwareKeyboardPhaseProtected FirmwareKeyboardProtectedMemory
open FirmwareKeyboardPhaseSiteTrace FirmwareKeyboardSiteTrace

def bodySites : List Site := [.inc_sp_0,.inc_sp_1,.push_cs,.pop_private_ds,.save_si,.load_cursor,.load_input_segment,.push_input_segment,.pop_input_ds,.load_key,.push_private_cs,.pop_private_ds_after_key,.save_cursor,.save_key,.restore_si,.load_return_ip,.push_return_ip,.restore_key,.inc_sp_2,.inc_sp_3,.restore_ds,.dec_sp_0,.dec_sp_1,.dec_sp_2,.dec_sp_3]

set_option maxHeartbeats 1000000 in
/-- Construct all25 actual handler steps and the decoded IRET endpoint.
Intermediate states are obtained from proved instruction fragments. The real input word, saved return frame and register preservation are derived
from RAM; queue semantics and original-main environment transport are separate. -/
theorem body_return_site_path_exists {entered : State} (loaded : HandlerCodeLoaded entered.memory)
    (cs : entered.segments .cs=keyboardSegment) (ss : entered.segments .ss=0x7c0)
    (entry : entered.ip=0) (forward : entered.flags.direction=false)
    (stack : (entered.regs .sp).toNat+5<65536) :
    ∃ out, PlainSteps 25 entered out ∧ out.ip=47 ∧ HandlerCodeLoaded out.memory ∧
      ArchitectureCore.decode (fetch out)=some (.iret,1) ∧ out.regs .sp=entered.regs .sp ∧
      out.segments .ss=entered.segments .ss ∧ Frame entered out ∧ out.regs .si=entered.regs .si ∧
      BootFrame (entered.regs .sp) entered.memory out.memory ∧
      read16 out.memory (physical 0x7c0 (entered.regs .sp))=100 ∧
      out.segments .ds=read16 entered.memory (physical 0x7c0 (entered.regs .sp+2)) ∧
      out.regs .ax=read16 out.memory (physical keyboardSegment 260) ∧
      out.regs .ax=read16 entered.memory (physical inputSegment
        (read16 entered.memory (physical keyboardSegment 256))) ∧
      (∀ point,SafePoint point → out.memory point=entered.memory point) ∧
      read16 out.memory (physical keyboardSegment 256)=read16 entered.memory (physical keyboardSegment 256)+2 ∧
      SitePath bodySites entered out := by
  have four:=handler_four_actual (entered:=entered) loaded cs ss entry false false false false
  have plain4:=phase_frame false [.inc_sp_0,.inc_sp_1,.push_cs,.pop_private_ds] loaded cs ss
    (by intro site equal;cases equal;exact entry) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) four.1
  have first : ∃ out, PlainSteps 4 entered out ∧ out.ip=4 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=entered.regs .sp+2 ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment ∧ out.flags.direction=false ∧ Frame entered out ∧ out.regs .si=entered.regs .si ∧
      BootFrame (entered.regs .sp) entered.memory out.memory ∧
      out.memory=write16 entered.memory (physical 0x7c0 (entered.regs .sp)) keyboardSegment := by
    exact ⟨_,plain4.1,four.2.1,four.2.2.2.2.2.2.2,four.2.2.1,
      (four.2.2.2.2.2.1 .cs (by decide)).trans cs,
      (four.2.2.2.2.2.1 .ss (by decide)).trans ss,four.2.2.2.2.1,
      four.2.2.2.2.2.2.1.trans forward,plain4.2.2.2.2.2,rfl,by rw [four.2.2.2.1,ss];exact boot_store _ _ _,by rw [four.2.2.2.1,ss]⟩
  obtain ⟨s4,run4,ip4,code4,sp4,cs4,ss4,ds4,df4,frame4,si4,boot4,memory4⟩:=first
  have p4:=(phase_protected false [.inc_sp_0,.inc_sp_1,.push_cs,.pop_private_ds] loaded cs ss
    (by intro site equal;cases equal;exact entry) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run4.cpu).2.2.2.2.2
  have l4:=(phase_site_path false [.inc_sp_0,.inc_sp_1,.push_cs,.pop_private_ds] loaded cs ss
    (by intro site equal;cases equal;exact entry) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run4.cpu).1
  have six:=save_cursor_actual (before:=s4) code4 cs4 ds4 ip4
  have plain6:=phase_frame true [.save_si,.load_cursor] code4 cs4 ss4
    (by intro site equal;cases equal;exact ip4) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPopDs]) (by intro _;exact ds4) six.cpu
  have second : ∃ out, PlainSteps 2 s4 out ∧ out.ip=12 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s4.regs .sp ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.flags.direction=false ∧ Frame s4 out ∧
      read16 out.memory (physical keyboardSegment 258)=entered.regs .si ∧
      BootFrame (entered.regs .sp) entered.memory out.memory ∧
      out.regs .si=read16 entered.memory (physical keyboardSegment 256) ∧
      (∀ cursor,read16 out.memory (physical inputSegment cursor)=read16 entered.memory (physical inputSegment cursor)) := by
    exact ⟨_,plain6.1,six.entry,six.code,six.registers .sp (by decide),
      (congrFun six.segments .cs).trans cs4,(congrFun six.segments .ss).trans ss4,
      (congrArg Flags.direction six.flags).trans df4,plain6.2.2.2.2.2,six.saved.trans si4,by rw [six.memory];exact boot4.trans (private_store _ _ _ _),by
      rw [six.cursor,memory4];exact FirmwareKeyboardInputSavedRam.boot_word _ _ (by decide) (by decide),by
      intro cursor
      rw [six.memory,FirmwareKeyboardInputSavedRam.input_private_word,memory4]
      exact FirmwareKeyboardInputSavedRam.input_boot_word _ _ _ _⟩
  obtain ⟨s6,run6,ip6,code6,sp6,cs6,ss6,df6,frame6,saved6,boot6,cursor6,input6⟩:=second
  have p6:=(phase_protected true [.save_si,.load_cursor] code4 cs4 ss4
    (by intro site equal;cases equal;exact ip4) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPopDs]) (by intro _;exact ds4) run6.cpu).2.2.2.2.2
  have l6:=(phase_site_path true [.save_si,.load_cursor] code4 cs4 ss4
    (by intro site equal;cases equal;exact ip4) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPopDs]) (by intro _;exact ds4) run6.cpu).1
  obtain ⟨s20,run20,ip20,code20,cs20,ss20,ds20,sp20,key20,cursor20,saved20,memory20⟩:=
    private_input_memory_exists code6 cs6 ss6 ip6 df6
  have plain20:=phase_frame false [.load_input_segment,.push_input_segment,.pop_input_ds,.load_key,.push_private_cs,.pop_private_ds_after_key] code6 cs6 ss6
    (by intro site equal;cases equal;exact ip6) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run20

  have p20:=(phase_protected false [.load_input_segment,.push_input_segment,.pop_input_ds,.load_key,.push_private_cs,.pop_private_ds_after_key] code6 cs6 ss6
    (by intro site equal;cases equal;exact ip6) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run20).2.2.2.2.2
  have l20:=(phase_site_path false [.load_input_segment,.push_input_segment,.pop_input_ds,.load_key,.push_private_cs,.pop_private_ds_after_key] code6 cs6 ss6
    (by intro site equal;cases equal;exact ip6) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run20).1
  have stack6 : s6.regs .sp-2=entered.regs .sp := by
    rw [sp6,sp4];exact BitVec.add_sub_cancel _ _
  have boot20 : BootFrame (entered.regs .sp) entered.memory s20.memory := by
    rw [memory20,stack6]
    exact (boot6.trans (boot_store _ _ _)).trans (boot_store _ _ _)
  have key20Origin : s20.regs .ax=read16 entered.memory (physical inputSegment
      (read16 entered.memory (physical keyboardSegment 256))) := by
    rw [key20,FirmwareKeyboardInputSavedRam.segment_input_read s6 ss6,cursor6]
    exact input6 _
  have cursor20Origin : s20.regs .si=read16 entered.memory (physical keyboardSegment 256)+2 := by
    exact cursor20.trans (congrArg (fun x : Word=>x+2) ((FirmwareKeyboardInputSavedRam.segment_si s6).trans cursor6))
  have fourteen:=commit_key_actual (before:=s20) code20 cs20 ds20 ip20
  have plain14:=phase_frame true [.save_cursor,.save_key] code20 cs20 ss20
    (by intro site equal;cases equal;exact ip20) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPopDs]) (by intro _;exact ds20) fourteen.1
  have third : ∃ out, PlainSteps 2 s20 out ∧ out.ip=28 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s20.regs .sp ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment ∧ Frame s20 out ∧
      read16 out.memory (physical keyboardSegment 258)=entered.regs .si ∧
      BootFrame (entered.regs .sp) entered.memory out.memory ∧
      read16 out.memory (physical keyboardSegment 260)=read16 entered.memory (physical inputSegment
        (read16 entered.memory (physical keyboardSegment 256))) ∧
      read16 out.memory (physical keyboardSegment 256)=read16 entered.memory (physical keyboardSegment 256)+2 := by
    exact ⟨_,plain14.1,fourteen.2.1,fourteen.2.2.2.2.2.1,
      congrFun fourteen.2.2.1 .sp,(congrFun fourteen.2.2.2.1 .cs).trans cs20,
      (congrFun fourteen.2.2.2.1 .ss).trans ss20,(congrFun fourteen.2.2.2.1 .ds).trans ds20,plain14.2.2.2.2.2,
      (FirmwareKeyboardInputSavedRam.commit_saved s20 ds20).trans (saved20.trans saved6),(by rw [FirmwareKeyboardCommitKey.saved_memory s20 ds20]; exact (boot20.trans (private_store _ _ _ _)).trans (private_store _ _ _ _)),
      fourteen.2.2.2.2.2.2.2.trans key20Origin, fourteen.2.2.2.2.2.2.1.trans cursor20Origin⟩
  obtain ⟨s14,run14,ip14,code14,sp14,cs14,ss14,ds14,frame14,saved14,boot14,key14,cursor14⟩:=third
  have p14:=(phase_protected true [.save_cursor,.save_key] code20 cs20 ss20
    (by intro site equal;cases equal;exact ip20) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPopDs]) (by intro _;exact ds20) run14.cpu).2.2.2.2.2
  have l14:=(phase_site_path true [.save_cursor,.save_key] code20 cs20 ss20
    (by intro site equal;cases equal;exact ip20) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPopDs]) (by intro _;exact ds20) run14.cpu).1
  have sixteen:=restore_si_actual (before:=s14) code14 cs14 ds14 ip14
  have plain16:=phase_frame false [.restore_si,.load_return_ip] code14 cs14 ss14
    (by intro site equal;cases equal;exact ip14) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) sixteen.1
  have fourth : ∃ out, PlainSteps 2 s14 out ∧ out.ip=35 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s14.regs .sp ∧ out.segments .cs=keyboardSegment ∧
      out.segments .ss=0x7c0 ∧ out.segments .ds=keyboardSegment ∧ Frame s14 out ∧ out.regs .si=entered.regs .si ∧
      BootFrame (entered.regs .sp) entered.memory out.memory ∧ out.regs .ax=100 ∧
      read16 out.memory (physical keyboardSegment 260)=read16 entered.memory (physical inputSegment
        (read16 entered.memory (physical keyboardSegment 256))) ∧
      read16 out.memory (physical keyboardSegment 256)=read16 entered.memory (physical keyboardSegment 256)+2 := by
    have sp' : (loadReturnIp s14).regs .sp=s14.regs .sp := rfl
    have cs' : (loadReturnIp s14).segments .cs=keyboardSegment := cs14
    have ss' : (loadReturnIp s14).segments .ss=0x7c0 := ss14
    have ds' : (loadReturnIp s14).segments .ds=keyboardSegment := ds14
    exact ⟨_,plain16.1,sixteen.2.1,sixteen.2.2.1,sp',cs',ss',ds',plain16.2.2.2.2.2,sixteen.2.2.2.1.trans saved14,by rw [sixteen.2.2.2.2.2.1];exact boot14,
      sixteen.2.2.2.2.1,by rw [sixteen.2.2.2.2.2.1];exact key14,by rw [sixteen.2.2.2.2.2.1];exact cursor14⟩
  obtain ⟨s16,run16,ip16,code16,sp16,cs16,ss16,ds16,frame16,si16,boot16,ax16,key16,cursor16⟩:=fourth
  have p16:=(phase_protected false [.restore_si,.load_return_ip] code14 cs14 ss14
    (by intro site equal;cases equal;exact ip14) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run16.cpu).2.2.2.2.2
  have l16:=(phase_site_path false [.restore_si,.load_return_ip] code14 cs14 ss14
    (by intro site equal;cases equal;exact ip14) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run16.cpu).1
  have stack16 : s16.regs .sp=entered.regs .sp+2 := sp16.trans (sp14.trans (sp20.trans (sp6.trans sp4)))
  have noWrap : (entered.regs .sp+2).toNat=(entered.regs .sp).toNat+2 := by
    change ((entered.regs .sp).toNat+2)%65536=(entered.regs .sp).toNat+2
    exact Nat.mod_eq_of_lt (by omega)
  have lower : 2≤(s16.regs .sp).toNat := by rw [stack16,noWrap];omega
  have eighteen:=push_restore_actual (before:=s16) code16 cs16 ds16 ss16 ip16 lower
  have plain18:=phase_frame false [.push_return_ip,.restore_key] code16 cs16 ss16
    (by intro site equal;cases equal;exact ip16) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) eighteen.1
  have fifth : ∃ out, PlainSteps 2 s16 out ∧ out.ip=40 ∧ HandlerCodeLoaded out.memory ∧
      out.regs .sp=s16.regs .sp-2 ∧ out.segments .cs=keyboardSegment ∧ out.segments .ss=0x7c0 ∧ Frame s16 out ∧ out.regs .si=entered.regs .si ∧
      BootFrame (entered.regs .sp) entered.memory out.memory ∧
      read16 out.memory (physical 0x7c0 (entered.regs .sp))=100 ∧
      out.regs .ax=read16 out.memory (physical keyboardSegment 260) ∧
      out.regs .ax=read16 entered.memory (physical inputSegment
        (read16 entered.memory (physical keyboardSegment 256))) ∧
      read16 out.memory (physical keyboardSegment 256)=read16 entered.memory (physical keyboardSegment 256)+2 := by
    have cs' : (restoreKey s16).segments .cs=keyboardSegment := cs16
    have ss' : (restoreKey s16).segments .ss=0x7c0 := ss16
    have si' : (restoreKey s16).regs .si=s16.regs .si := rfl
    exact ⟨_,plain18.1,eighteen.2.1,eighteen.2.2.1,eighteen.2.2.2.2.2.1,cs',ss',plain18.2.2.2.2.2,si'.trans si16,by
      rw [return_memory s16 ss16,stack16,BitVec.add_sub_cancel];exact boot16.trans (boot_store _ _ _),by
      have key:=eighteen.2.2.2.1
      rw [stack16,BitVec.add_sub_cancel] at key
      exact key.trans ax16,eighteen.2.2.2.2.1,by
      rw [eighteen.2.2.2.2.1,return_memory s16 ss16]
      exact (FirmwareKeyboardInputSavedRam.boot_word _ _ (by decide) (by decide)).trans key16,by
      rw [return_memory s16 ss16]
      exact (FirmwareKeyboardInputSavedRam.boot_word _ _ (by decide) (by decide)).trans cursor16⟩
  obtain ⟨s18,run18,ip18,code18,sp18,cs18,ss18,frame18,si18,boot18,return18,key18,keyOrigin18,cursor18⟩:=fifth
  have p18:=(phase_protected false [.push_return_ip,.restore_key] code16 cs16 ss16
    (by intro site equal;cases equal;exact ip16) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run18.cpu).2.2.2.2.2
  have l18:=(phase_site_path false [.push_return_ip,.restore_key] code16 cs16 ss16
    (by intro site equal;cases equal;exact ip16) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) run18.cpu).1
  have final:=exit_actual (before:=s18) code18 cs18 ip18
  have plain25:=phase_frame false [.inc_sp_2,.inc_sp_3,.restore_ds,.dec_sp_0,.dec_sp_1,.dec_sp_2,.dec_sp_3] code18 cs18 ss18
    (by intro site equal;cases equal;exact ip18) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) final.1

  have p25:=(phase_protected false [.inc_sp_2,.inc_sp_3,.restore_ds,.dec_sp_0,.dec_sp_1,.dec_sp_2,.dec_sp_3] code18 cs18 ss18
    (by intro site equal;cases equal;exact ip18) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) final.1).2.2.2.2.2
  have l25:=(phase_site_path false [.inc_sp_2,.inc_sp_3,.restore_ds,.dec_sp_0,.dec_sp_1,.dec_sp_2,.dec_sp_3] code18 cs18 ss18
    (by intro site equal;cases equal;exact ip18) (by simp [OrderedSites,nextSite]) (by simp)
    (by simp [ModeAllowed,NotPrivateStore]) (by simp) final.1).1
  refine ⟨_,PlainSteps.append (PlainSteps.append (PlainSteps.append (PlainSteps.append
    (PlainSteps.append (PlainSteps.append run4 run6) plain20.1) run14) run16) run18)
    plain25.1,final.2.1,final.2.2.1,final.2.2.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [final.2.2.2.2.1,sp18,stack16]
    exact BitVec.add_sub_cancel _ _
  · have unchanged : (stage7 s18).segments .ss=s18.segments .ss := rfl
    exact unchanged.trans (ss18.trans ss.symm)

  · exact Frame.trans (Frame.trans (Frame.trans (Frame.trans (Frame.trans
      (Frame.trans frame4 frame6) plain20.2.2.2.2.2) frame14) frame16) frame18)
      plain25.2.2.2.2.2

  · have unchanged : (stage7 s18).regs .si=s18.regs .si := rfl
    exact unchanged.trans si18

  · rw [final.2.2.2.2.2];exact boot18
  · rw [final.2.2.2.2.2];exact return18
  · change read16 s18.memory (physical (s18.segments .ss) ((s18.regs .sp+1)+1))=_
    rw [ss18,BitVec.add_assoc]
    change read16 s18.memory (physical 0x7c0 (s18.regs .sp+2))=_
    rw [sp18,stack16,BitVec.add_sub_cancel]
    exact saved_word boot18 2 (by decide) (by decide) stack
  · have unchanged : (stage7 s18).regs .ax=s18.regs .ax := rfl
    rw [unchanged,final.2.2.2.2.2];exact key18

  · have unchanged : (stage7 s18).regs .ax=s18.regs .ax := rfl
    exact unchanged.trans keyOrigin18

  · intro point safe
    exact (p25 point safe).trans ((p18 point safe).trans ((p16 point safe).trans
      ((p14 point safe).trans ((p20 point safe).trans ((p6 point safe).trans (p4 point safe))))))

  · rw [final.2.2.2.2.2];exact cursor18

  · exact SitePath.append (SitePath.append (SitePath.append (SitePath.append
      (SitePath.append (SitePath.append l4 l6) l20) l14) l16) l18) l25

end SectorLisp.X86.FirmwareKeyboardBodySiteTrace
#print axioms SectorLisp.X86.FirmwareKeyboardBodySiteTrace.body_return_site_path_exists
