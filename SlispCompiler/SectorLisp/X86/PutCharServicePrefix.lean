import SectorLisp.X86.InterpreterCpuPrefix
import SectorLisp.X86.BiosFirmwarePrefix
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharBiosFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Actual149 MOVAH/151 INT/firmware/IRET is a guarded prefix. Interrupt
layout follows from unchanged SP/SS after the real MOV. The same finite
firmware witness derives the request and full BIOS return/code frame. -/
theorem put_char_service_prefix {before : State} {world : BiosWorld}
    (witness : TeletypeFirmwareWitness (putCharRequestState before) world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0) :
    BiosExecutionPrefix (fun state => state.ip=118) (witness.firmwareCount+3) before
      (iretData witness.exited) world witness.after [.teletype witness.request] ∧
      PutCharBiosPost (putCharRequestState before) (iretData witness.exited) witness.request world witness.after ∧
      RuntimeCodeLoaded (iretData witness.exited) := by
  have first := put_char_cpu_prefix code .request entry (by decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (putCharRequestState before) world world [] at first
  have requestIp : (putCharRequestState before).ip=151 := by change before.ip+2=151; rw [entry]; rfl
  have requestCode : RuntimeCodeLoaded (putCharRequestState before) := code
  have requestFrame := put_char_request_frame before
  have segments : (putCharRequestState before).segments=before.segments := requestFrame.2.2.2.1
  have stack : (putCharRequestState before).regs .sp=before.regs .sp := requestFrame.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun segments .ss).trans layout.ss,by rw [stack]; exact layout.lower,by rw [stack]; exact layout.upper⟩
  have servicePrefix := teletype_firmware_prefix witness requestCode requestIp
  have full := teletype_firmware_witness_execution witness requestLayout requestCode requestIp
  have post := full.2.2
  have outCode := put_char_bios_code requestLayout post requestCode ((congrFun segments .cs).trans cs)
  exact ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.nil_append] using bios_prefix_append first servicePrefix,post,outCode⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_service_prefix
