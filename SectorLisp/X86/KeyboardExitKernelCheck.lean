import SectorLisp.X86.KeyboardReturnWordKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardExit
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

def stage1 (before : State) : State := RuntimeCore.execute false (.base (.incWord .sp)) 1 before
def stage2 (before : State) : State := RuntimeCore.execute false (.base (.incWord .sp)) 1 (stage1 before)
def stage3 (before : State) : State := RuntimeCore.execute false (.popSegment .ds) 1 (stage2 before)
def stage4 (before : State) : State := RuntimeCore.execute false (.base (.decWord .sp)) 1 (stage3 before)
def stage5 (before : State) : State := RuntimeCore.execute false (.base (.decWord .sp)) 1 (stage4 before)
def stage6 (before : State) : State := RuntimeCore.execute false (.base (.decWord .sp)) 1 (stage5 before)
def stage7 (before : State) : State := RuntimeCore.execute false (.base (.decWord .sp)) 1 (stage6 before)

/-- The final straight-line handler suffix restores the original stack depth,
changes no memory and preserves CS. Its DS value comes from actual stack RAM. -/
theorem exit_frame (before : State) :
    (stage7 before).memory=before.memory ∧
    (stage7 before).segments .cs=before.segments .cs ∧
    (stage7 before).regs .sp=before.regs .sp := by
  refine ⟨rfl,rfl,?_⟩
  change ((((((before.regs .sp+1)+1)+2)-1)-1)-1)-1=before.regs .sp
  simp only [BitVec.sub_sub,BitVec.add_assoc]
  change before.regs .sp+4-4=before.regs .sp
  exact BitVec.add_sub_cancel _ _

/-- All seven IP40..46 instructions are decoded from the loaded original
handler. The final actual state has the decoded IRET at IP47 and the same SP;
this is a suffix proof, not the complete firmware service or ABI theorem. -/
theorem exit_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (entry : before.ip=40) :
    ArchitectureCore.Steps 7 before (stage7 before) ∧ (stage7 before).ip=47 ∧
    HandlerCodeLoaded (stage7 before).memory ∧
    ArchitectureCore.decode (fetch (stage7 before))=some (.iret,1) ∧
    (stage7 before).regs .sp=before.regs .sp ∧ (stage7 before).memory=before.memory := by
  have code1 : HandlerCodeLoaded before.memory := loaded
  have cs1 : before.segments .cs=keyboardSegment := cs
  have ip1 : before.ip=40 := entry
  have step1 : ArchitectureCore.Step before (stage1 before) := by
    refine ⟨siteInstruction .inc_sp_2,1,handler_site_decode code1 cs1 .inc_sp_2 ip1,?_⟩
    exact ArchitectureCore.Action.base false (.base (.incWord .sp)) 1 before
  have code2 : HandlerCodeLoaded (stage1 before).memory := loaded
  have cs2 : (stage1 before).segments .cs=keyboardSegment := cs
  have ip2 : (stage1 before).ip=41 := by
    change before.ip+1=41
    rw [entry];rfl
  have step2 : ArchitectureCore.Step (stage1 before) (stage2 before) := by
    refine ⟨siteInstruction .inc_sp_3,1,handler_site_decode code2 cs2 .inc_sp_3 ip2,?_⟩
    exact ArchitectureCore.Action.base false (.base (.incWord .sp)) 1 (stage1 before)
  have code3 : HandlerCodeLoaded (stage2 before).memory := loaded
  have cs3 : (stage2 before).segments .cs=keyboardSegment := cs
  have ip3 : (stage2 before).ip=42 := by
    change before.ip+1+1=42
    rw [entry];rfl
  have step3 : ArchitectureCore.Step (stage2 before) (stage3 before) := by
    refine ⟨siteInstruction .restore_ds,1,handler_site_decode code3 cs3 .restore_ds ip3,?_⟩
    exact ArchitectureCore.Action.base false (.popSegment .ds) 1 (stage2 before)
  have code4 : HandlerCodeLoaded (stage3 before).memory := loaded
  have cs4 : (stage3 before).segments .cs=keyboardSegment := cs
  have ip4 : (stage3 before).ip=43 := by
    change before.ip+1+1+1=43
    rw [entry];rfl
  have step4 : ArchitectureCore.Step (stage3 before) (stage4 before) := by
    refine ⟨siteInstruction .dec_sp_0,1,handler_site_decode code4 cs4 .dec_sp_0 ip4,?_⟩
    exact ArchitectureCore.Action.base false (.base (.decWord .sp)) 1 (stage3 before)
  have code5 : HandlerCodeLoaded (stage4 before).memory := loaded
  have cs5 : (stage4 before).segments .cs=keyboardSegment := cs
  have ip5 : (stage4 before).ip=44 := by
    change before.ip+1+1+1+1=44
    rw [entry];rfl
  have step5 : ArchitectureCore.Step (stage4 before) (stage5 before) := by
    refine ⟨siteInstruction .dec_sp_1,1,handler_site_decode code5 cs5 .dec_sp_1 ip5,?_⟩
    exact ArchitectureCore.Action.base false (.base (.decWord .sp)) 1 (stage4 before)
  have code6 : HandlerCodeLoaded (stage5 before).memory := loaded
  have cs6 : (stage5 before).segments .cs=keyboardSegment := cs
  have ip6 : (stage5 before).ip=45 := by
    change before.ip+1+1+1+1+1=45
    rw [entry];rfl
  have step6 : ArchitectureCore.Step (stage5 before) (stage6 before) := by
    refine ⟨siteInstruction .dec_sp_2,1,handler_site_decode code6 cs6 .dec_sp_2 ip6,?_⟩
    exact ArchitectureCore.Action.base false (.base (.decWord .sp)) 1 (stage5 before)
  have code7 : HandlerCodeLoaded (stage6 before).memory := loaded
  have cs7 : (stage6 before).segments .cs=keyboardSegment := cs
  have ip7 : (stage6 before).ip=46 := by
    change before.ip+1+1+1+1+1+1=46
    rw [entry];rfl
  have step7 : ArchitectureCore.Step (stage6 before) (stage7 before) := by
    refine ⟨siteInstruction .dec_sp_3,1,handler_site_decode code7 cs7 .dec_sp_3 ip7,?_⟩
    exact ArchitectureCore.Action.base false (.base (.decWord .sp)) 1 (stage6 before)
  have finalIp : (stage7 before).ip=47 := by
    change before.ip+1+1+1+1+1+1+1=47
    rw [entry];rfl
  have finalCode : HandlerCodeLoaded (stage7 before).memory := loaded
  have finalCs : (stage7 before).segments .cs=keyboardSegment := cs
  exact ⟨.succ step1 (.succ step2 (.succ step3 (.succ step4 (.succ step5 (.succ step6 (.succ step7 (.zero _))))))),finalIp,finalCode,
    handler_site_decode finalCode finalCs .iret finalIp,(exit_frame before).2.2,(exit_frame before).1⟩

end SectorLisp.X86.FirmwareKeyboardExit
#print axioms SectorLisp.X86.FirmwareKeyboardExit.exit_frame
#print axioms SectorLisp.X86.FirmwareKeyboardExit.exit_actual
