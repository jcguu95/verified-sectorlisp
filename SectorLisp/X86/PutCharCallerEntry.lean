import SectorLisp.X86.GetObjectCallerDepth
import SectorLisp.X86.PutCharUntilHeads
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharBiosFrames

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Invert actual MOVAH149 and INT151/firmware/IRET before a READ caller
return. The current internal SP depth and decoded IP establish nonemptiness,
without any successful scanner endpoint. The SAME real firmware supplies
its request/count/world/events and returned153 frame, code and guarded prefix.
The independent video ABI is applied only to that extracted actual body. -/
theorem put_char_caller_until_entry_witness {original before out : State} {depth count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (bounded : depth<65534) (stack : before.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState before) world)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count before out world after events) :
    ∃ (witness : TeletypeFirmwareWitness (putCharRequestState before) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=1+(witness.firmwareCount+2+remaining) ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (1+(witness.firmwareCount+2))
        before (iretData witness.exited) world witness.after [.teletype witness.request] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining
        (iretData witness.exited) out witness.after after tailEvents ∧
      PutCharBiosPost (putCharRequestState before) (iretData witness.exited) witness.request world witness.after ∧
      RuntimeCodeLoaded (iretData witness.exited) ∧
      (iretData witness.exited).regs .sp=original.regs .sp-BitVec.ofNat 16 depth ∧
      ¬getObjectScanOrCaller original (iretData witness.exited) := by
  obtain ⟨auxiliary,requestCount,requestEqual,requestTail⟩ := put_char_until_cpu_head code .request entry
    (get_object_internal_marker_count entry (by decide) bounded stack run) run
  have fixed : RuntimeCore.execute auxiliary (putCharSiteInstruction .request) 2 before=putCharRequestState before := rfl
  simp only [putCharSiteLength] at requestTail
  rw [fixed] at requestTail
  have requestIp : (putCharRequestState before).ip=151 := by
    change before.ip+2=151
    rw [entry]
    rfl
  have requestCode : RuntimeCodeLoaded (putCharRequestState before) := code
  have requestFrame := put_char_request_frame before
  have segments : (putCharRequestState before).segments=before.segments := requestFrame.2.2.2.1
  have requestSp : (putCharRequestState before).regs .sp=before.regs .sp := requestFrame.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun segments .ss).trans layout.ss,by rw [requestSp]; exact layout.lower,by rw [requestSp]; exact layout.upper⟩
  have requestStack : (putCharRequestState before).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := requestSp.trans stack
  obtain ⟨witness,remaining,tailEvents,countEqual,eventList,tail⟩ := put_char_until_teletype_witness requestCode requestIp
    (get_object_internal_marker_count requestIp (by decide) bounded requestStack requestTail) assumption requestTail
  have call := teletype_firmware_witness_execution witness requestLayout requestCode requestIp
  have post := call.2.2
  have returnedCode := put_char_bios_code requestLayout post requestCode ((congrFun segments .cs).trans cs)
  have afterStack : (iretData witness.exited).regs .sp=original.regs .sp-BitVec.ofNat 16 depth :=
    post.stack.trans requestStack
  have afterActive := get_object_internal_marker_active post.entry (by decide) bounded afterStack
  have firstStep : RuntimeCore.Step before (putCharRequestState before) :=
    ⟨false,RuntimeCore.runtime_operand_site code .at149 entry false⟩
  have requestPrefix := bios_prefix_cpu_one (get_object_internal_marker_active entry (by decide) bounded stack) firstStep world
  have decoded := ArchitectureCore.runtime_decode_window requestCode 151 2 requestIp (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  have actualCall : BiosMachineCall (witness.firmwareCount+2) (putCharRequestState before)
      (iretData witness.exited) world witness.after (.teletype witness.request) :=
    .run decoded witness.valid witness.firmware witness.returned witness.service rfl
  have servicePrefix := bios_prefix_service_one
    (get_object_internal_marker_active requestIp (by decide) bounded requestStack) actualCall
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) (1+(witness.firmwareCount+2))
      before (iretData witness.exited) world witness.after [.teletype witness.request] := by
    simpa only [List.nil_append] using bios_prefix_append requestPrefix servicePrefix
  exact ⟨witness,remaining,tailEvents,by omega,eventList,prefixRun,tail,post,returnedCode,afterStack,afterActive⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.put_char_caller_until_entry_witness
