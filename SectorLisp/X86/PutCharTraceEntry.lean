import SectorLisp.X86.PutCharBiosInversion
import SectorLisp.X86.PutCharEntry
import SectorLisp.X86.PutCharBiosFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem output_trace_nonempty {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    {offset : Word} (entry : st.ip=offset) (apart : offset≠118) (finish : out.ip=118)
    (run : BiosExecution count st out world after events) : count≠0 := by
  apply bios_execution_nonempty ?_ run
  intro same
  have equal := congrArg State.ip same
  rw [entry,finish] at equal
  exact apart equal

/-- Invert the real149 MOVAH/151 INT/firmware/IRET prefix of a raw trace.
The interrupt layout is derived after the actual MOV; the original layout
and the MOV's unchanged SP/SS prove it. The witness and remaining trace are
extracted, and the existing BIOS proof attaches the complete returned frame.
No successful output procedure or rendered glyph is an input. -/
theorem put_char_trace_entry_witness {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149) (finish : out.ip=118)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState before) world)
    (run : BiosExecution count before out world after events) :
    ∃ (witness : TeletypeFirmwareWitness (putCharRequestState before) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=1+(witness.firmwareCount+2+remaining) ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecution remaining (iretData witness.exited) out witness.after after tailEvents ∧
      PutCharBiosPost (putCharRequestState before) (iretData witness.exited) witness.request world witness.after ∧
      RuntimeCodeLoaded (iretData witness.exited) := by
  obtain ⟨auxiliary,requestCount,requestEqual,requestTail⟩ := put_char_trace_cpu_head code .request entry
    (output_trace_nonempty entry (by decide) finish run) run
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
  have stack : (putCharRequestState before).regs .sp=before.regs .sp := requestFrame.2.2.2.2.2 .sp (by decide)
  have requestLayout : InterruptLayout (putCharRequestState before) :=
    ⟨(congrFun segments .ss).trans layout.ss,by rw [stack]; exact layout.lower,by rw [stack]; exact layout.upper⟩
  obtain ⟨witness,remaining,tailEvents,countEqual,eventList,tail⟩ := put_char_trace_teletype_witness requestCode requestIp
    (output_trace_nonempty requestIp (by decide) finish requestTail) assumption requestTail
  have call := teletype_firmware_witness_execution witness requestLayout requestCode requestIp
  have post := call.2.2
  have returnedCode := put_char_bios_code requestLayout post requestCode ((congrFun segments .cs).trans cs)
  exact ⟨witness,remaining,tailEvents,by omega,eventList,tail,post,returnedCode⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_trace_entry_witness
