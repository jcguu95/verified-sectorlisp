import SectorLisp.X86.PutCharServicePrefix
import SectorLisp.X86.PutCharSuffixPrefix
import SectorLisp.X86.PutCharTraceCharacter
import SectorLisp.X86.PutCharSingle
import SectorLisp.X86.PutCharCrPrefix
import SectorLisp.X86.PutCharCr

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem request_interrupt_layout {before : State} (layout : InterruptLayout before) :
    InterruptLayout (putCharRequestState before) := by
  have moved := put_char_request_frame before
  exact ⟨(congrFun moved.2.2.2.1 .ss).trans layout.ss,
    by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.lower,
    by rw [moved.2.2.2.2.2 .sp (by decide)]; exact layout.upper⟩

/-- Full actual nonCR149 output/RET is a guarded prefix. The same finite
firmware witness supplies its request, count, original caller word and frame. -/
theorem put_char_single_prefix {before : State} {world : BiosWorld}
    (video : TeletypeFirmwareWitness (putCharRequestState before) world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (notCr : readByteReg before .al≠BitVec.ofNat 8 13) :
    BiosExecutionPrefix (fun state => state.ip=118) (video.firmwareCount+7) before
      (putCharReturn (iretData video.exited)) world video.after [.teletype video.request] ∧
      PutCharSinglePost before (putCharReturn (iretData video.exited)) video.request world video.after := by
  have service := put_char_service_prefix video code entry layout cs
  have afterNotCr : readByteReg (iretData video.exited) .al≠BitVec.ofNat 8 13 := by
    rw [put_char_trace_character service.2.1]
    exact notCr
  have returned := put_char_return_prefix service.2.2 service.2.1.entry afterNotCr video.after
  have full := put_char_single_execution code entry cs (request_interrupt_layout layout) notCr
    video.valid video.firmware video.returned video.service video.abi
  exact ⟨by simpa [Nat.add_assoc,List.append_nil] using bios_prefix_append service.1 returned.1,full.2.2⟩

/-- Actual first CR service/CMP/JE/XOR reaches the second LF149 request.
Every earlier interpreter IP is guarded; actual XOR AF stays explicit. -/
theorem put_char_cr_first_prefix {before : State} {world : BiosWorld}
    (video : TeletypeFirmwareWitness (putCharRequestState before) world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (cr : readByteReg before .al=BitVec.ofNat 8 13) (auxiliary : Bool) :
    BiosExecutionPrefix (fun state => state.ip=118) (video.firmwareCount+6) before
      (putCharLfStart auxiliary video.exited) world video.after [.teletype video.request] ∧
      PutCharCrPrefixPost before (putCharLfStart auxiliary video.exited) video.request world video.after := by
  have service := put_char_service_prefix video code entry layout cs
  have afterCr : readByteReg (iretData video.exited) .al=BitVec.ofNat 8 13 :=
    (put_char_trace_character service.2.1).trans cr
  have dispatch := put_char_dispatch_prefix service.2.2 service.2.1.entry video.after
  have lfIp : (putCharDispatch (iretData video.exited)).ip=147 := by
    simpa only [if_pos afterCr] using dispatch.2.2.entry
  have lf := put_char_lf_prefix dispatch.2.1 lfIp auxiliary video.after
  have full := put_char_cr_prefix_execution code entry cs (request_interrupt_layout layout) cr
    video.valid video.firmware video.returned video.service video.abi auxiliary
  exact ⟨by simpa [putCharLfStart,Nat.add_assoc,List.nil_append,List.append_nil] using
    bios_prefix_append service.1 (bios_prefix_append dispatch.1 lf.1),full.2.2⟩

/-- Both original CR/LF firmware witnesses produce the complete guarded
output/RET prefix. The first frame derives the second layout and CS; no
fresh resource assumption or selected interpreter output is supplied. -/
theorem put_char_cr_complete_prefix {before : State} {world : BiosWorld}
    (first : TeletypeFirmwareWitness (putCharRequestState before) world) (auxiliary : Bool)
    (second : TeletypeFirmwareWitness (putCharRequestState (putCharLfStart auxiliary first.exited)) first.after)
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (cr : readByteReg before .al=BitVec.ofNat 8 13) :
    BiosExecutionPrefix (fun state => state.ip=118) (first.firmwareCount+second.firmwareCount+13) before
      (putCharReturn (iretData second.exited)) world second.after [.teletype first.request,.teletype second.request] ∧
      PutCharCrPost before (putCharReturn (iretData second.exited)) (putCharLfStart auxiliary first.exited)
        first.request second.request world second.after := by
  have prefixRun := put_char_cr_first_prefix first code entry layout cs cr auxiliary
  have post := prefixRun.2
  have lfLayout : InterruptLayout (putCharLfStart auxiliary first.exited) :=
    ⟨(congrFun post.segments .ss).trans layout.ss,
      by rw [post.stack]; exact layout.lower,by rw [post.stack]; exact layout.upper⟩
  have lfCs := (congrFun post.segments .cs).trans cs
  have notCr : readByteReg (putCharLfStart auxiliary first.exited) .al≠BitVec.ofNat 8 13 := by
    rw [post.character]
    decide
  have tail := put_char_single_prefix second post.code post.entry lfLayout lfCs notCr
  have full := put_char_cr_execution code entry cs (request_interrupt_layout layout) cr
    first.valid first.firmware first.returned first.service first.abi auxiliary
    second.valid second.firmware second.returned second.service second.abi
  exact ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.cons_append,List.nil_append] using
    bios_prefix_append prefixRun.1 tail.1,full.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_single_prefix
#print axioms SectorLisp.X86.put_char_cr_first_prefix
#print axioms SectorLisp.X86.put_char_cr_complete_prefix
