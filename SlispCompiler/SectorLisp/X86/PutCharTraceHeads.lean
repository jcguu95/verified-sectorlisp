import SectorLisp.X86.BiosExecutionInversion

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Consumed-byte interfaces for the six real non-INT output sites. -/
inductive PutCharSite where
  | lf | request | compare | branch | exchange | returned
  deriving DecidableEq, Repr

def putCharSiteOffset : PutCharSite → Nat
  | .lf => 147 | .request => 149 | .compare => 153 | .branch => 155 | .exchange => 157 | .returned => 158

def putCharSiteLength : PutCharSite → Nat
  | .exchange | .returned => 1
  | _ => 2

def putCharSiteInstruction : PutCharSite → RuntimeCore.Instruction
  | .lf => .base (.xorByteImmediate .al (BitVec.ofNat 8 7))
  | .request => .moveByte (.reg .ah) (.immediate (BitVec.ofNat 8 14))
  | .compare => .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 13)))))
  | .branch => .base (.base (.core (.branch .equal (signedByte 246))))
  | .exchange => .base (.base (.core (.xchgReg .ax .dx)))
  | .returned => .base (.base (.core .ret))

theorem put_char_trace_certificate (site : PutCharSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (putCharSiteLength site)).map (fun i => binaryByte (putCharSiteOffset site+i))++suffix)=
      some (putCharSiteInstruction site,putCharSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem put_char_trace_decode {st : State} (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)) :
    RuntimeCore.decode (fetch st)=some (putCharSiteInstruction site,putCharSiteLength site) := by
  have consumed := fetch_runtime_prefix code (putCharSiteOffset site) (putCharSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have recognized := put_char_trace_certificate site ((fetch st).drop (putCharSiteLength site))
  rw [← consumed,List.take_append_drop] at recognized
  exact recognized

/-- Extract the actual output-site CPU instruction and its AF from a raw
annotated run, retaining the same remaining world/events and CPU endpoint. -/
theorem put_char_trace_cpu_head {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site))
    (nonempty : count≠0) (run : BiosExecution count st out world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecution remaining (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st)
        out world after events := by
  have decoded := put_char_trace_decode code site entry
  obtain ⟨remaining,middle,equal,first,tail⟩ := bios_execution_cpu_head decoded nonempty run
  obtain ⟨auxiliary,transition⟩ := first
  have same : RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st=middle := by
    simpa [RuntimeCore.stepWithAuxiliary,decoded] using transition
  rw [← same] at tail
  exact ⟨auxiliary,remaining,equal,tail⟩

private theorem put_char_call_event {count : Nat} {before out : State} {world after : BiosWorld} {event : BiosEvent}
    (decoded : ArchitectureCore.decode (fetch before)=some (.interrupt (BitVec.ofNat 8 16),2))
    (call : BiosMachineCall count before out world after event) : ∃ request, event=.teletype request := by
  have compatible := bios_machine_call_vector decoded call
  cases event with
  | teletype request => exact ⟨request,rfl⟩
  | keyboard key =>
    have different : BitVec.ofNat 8 16≠BitVec.ofNat 8 22 := by decide
    exact False.elim (different compatible)

/-- Raw INT151 must supply an actual video service event and finite firmware
chunk. The request is extracted from that call, not a desired output glyph. -/
theorem put_char_trace_teletype_head {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=151) (nonempty : count≠0)
    (run : BiosExecution count st out world after events) :
    ∃ callCount remaining middle next request tailEvents,
      count=callCount+remaining ∧ events=.teletype request::tailEvents ∧
      BiosMachineCall callCount st middle world next (.teletype request) ∧ 2≤callCount ∧
      BiosExecution remaining middle out next after tailEvents := by
  have decoded := ArchitectureCore.runtime_decode_window code 151 2 entry (by decide) (by decide)
    (ArchitectureCore.fixed_interrupt_certificate .teletype)
  obtain ⟨callCount,remaining,middle,next,event,tailEvents,equal,eventList,call,minimum,tail⟩ :=
    bios_execution_interrupt_head decoded nonempty run
  obtain ⟨request,eventSame⟩ := put_char_call_event decoded call
  cases eventSame
  exact ⟨callCount,remaining,middle,next,request,tailEvents,equal,eventList,call,minimum,tail⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_trace_certificate
#print axioms SectorLisp.X86.put_char_trace_decode
#print axioms SectorLisp.X86.put_char_trace_cpu_head
#print axioms SectorLisp.X86.put_char_trace_teletype_head
