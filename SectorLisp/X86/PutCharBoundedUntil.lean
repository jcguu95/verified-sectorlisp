import SectorLisp.X86.PutCharUntilEntry
import SectorLisp.X86.PutCharUntilTail
import SectorLisp.X86.BiosCoreFirstStopExact

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem bounded_until_nonempty {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (run : BiosExecutionUntil halt count before out world after events) : count≠0 :=
  bios_until_active_nonempty (excluded before bounded) run

/-- Generalize the actual PutChar entry/dispatch/LF/return inversion to a
stack-bounded operational stopping predicate. No token-reader endpoint118 is
required. Real instruction and BIOS frames derive each intermediate SP bound;
the exact observed firmware count/events/world/AF and guarded tail are retained.
The complete PutChar theorem will instantiate excluded by the caller SP boundary,
so these guards will be derived rather than supplied as a successful output. -/
theorem put_char_bounded_until_entry_witness {halt : State → Prop} {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=149)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (layout : InterruptLayout before) (cs : before.segments .cs=0x7c0)
    (assumption : TeletypeFirmwareAssumption (putCharRequestState before) world)
    (run : BiosExecutionUntil halt count before out world after events) :
    ∃ (witness : TeletypeFirmwareWitness (putCharRequestState before) world) (remaining : Nat) (tailEvents : List BiosEvent),
      count=1+(witness.firmwareCount+2+remaining) ∧ events=.teletype witness.request::tailEvents ∧
      BiosExecutionUntil halt remaining (iretData witness.exited) out witness.after after tailEvents ∧
      PutCharBiosPost (putCharRequestState before) (iretData witness.exited) witness.request world witness.after ∧
      RuntimeCodeLoaded (iretData witness.exited) := by
  obtain ⟨auxiliary,requestCount,requestEqual,requestTail⟩ := put_char_until_cpu_head code .request entry
    (bounded_until_nonempty excluded bounded run) run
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
  obtain ⟨witness,remaining,tailEvents,countEqual,eventList,tail⟩ := put_char_until_teletype_witness requestCode requestIp
    (bounded_until_nonempty excluded (by rw [stack]; exact bounded) requestTail) assumption requestTail
  have call := teletype_firmware_witness_execution witness requestLayout requestCode requestIp
  have post := call.2.2
  have returnedCode := put_char_bios_code requestLayout post requestCode ((congrFun segments .cs).trans cs)
  exact ⟨witness,remaining,tailEvents,by omega,eventList,tail,post,returnedCode⟩

theorem put_char_bounded_until_dispatch {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent} {ceiling : Nat}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=2+remaining ∧ BiosExecutionUntil halt remaining (putCharDispatch st) out world after events ∧
      RuntimeCodeLoaded (putCharDispatch st) ∧ PutCharDispatchPost st (putCharDispatch st) := by
  have compareIp : (putCharCompare st).ip=155 := by change st.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareSp : (putCharCompare st).regs .sp=st.regs .sp := rfl
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := put_char_until_cpu_head code .compare entry
    (bounded_until_nonempty excluded bounded run) run
  have firstFixed : RuntimeCore.execute firstAux (putCharSiteInstruction .compare) 2 st=putCharCompare st := rfl
  simp only [putCharSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ := put_char_until_cpu_head compareCode .branch compareIp
    (bounded_until_nonempty excluded (by rw [compareSp]; exact bounded) firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (putCharSiteInstruction .branch) 2 (putCharCompare st)=putCharDispatch st := rfl
  simp only [putCharSiteLength] at tail
  rw [secondFixed] at tail
  have dispatch := put_char_dispatch_execution code entry world
  exact ⟨remaining,by omega,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩

/-- Extract the actual XOR AL,7 at147 and its permitted AF, keeping the first-stop
remaining run at149. CR-to-LF meaning is supplied by put_lf_character when
the actual preceding branch establishes AL13. -/
theorem put_char_bounded_until_lf {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent} {ceiling : Nat}
    (code : RuntimeCodeLoaded st) (entry : st.ip=147)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ auxiliary remaining, count=1+remaining ∧ BiosExecutionUntil halt remaining (putLfState auxiliary st) out world after events ∧
      (putLfState auxiliary st).ip=149 ∧ RuntimeCodeLoaded (putLfState auxiliary st) := by
  obtain ⟨auxiliary,remaining,equal,tail⟩ := put_char_until_cpu_head code .lf entry
    (bounded_until_nonempty excluded bounded run) run
  have fixed : RuntimeCore.execute auxiliary (putCharSiteInstruction .lf) 2 st=putLfState auxiliary st := rfl
  simp only [putCharSiteLength] at tail
  rw [fixed] at tail
  have lf := (put_lf_execution code entry world).1 auxiliary
  exact ⟨auxiliary,remaining,by omega,tail,lf.2.2.1,lf.2.2.2⟩

/-- Invert the complete non-CR153→actual caller suffix. The first-stop trace
supplies CMP/JE/XCHG/RET; no desired caller IP or returned AX is an input.
The existing instruction proof attaches the real register/stack/RAM frame. -/
theorem put_char_bounded_until_return {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent} {ceiling : Nat}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=4+remaining ∧ BiosExecutionUntil halt remaining (putCharReturn st) out world after events ∧
      RuntimeCodeLoaded (putCharReturn st) ∧ PutCharReturnPost st (putCharReturn st) := by
  obtain ⟨dispatchCount,dispatchEqual,dispatchTail,dispatchCode,frame⟩ := put_char_bounded_until_dispatch code entry bounded excluded run
  have exchangeIp : (putCharDispatch st).ip=157 := by simpa only [if_neg notCr] using frame.entry
  obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := put_char_until_cpu_head dispatchCode .exchange exchangeIp
    (bounded_until_nonempty excluded (by rw [frame.registers]; exact bounded) dispatchTail) dispatchTail
  have exchangeFixed : RuntimeCore.execute exchangeAux (putCharSiteInstruction .exchange) 1 (putCharDispatch st)=putCharExchange st := rfl
  simp only [putCharSiteLength] at exchangeTail
  rw [exchangeFixed] at exchangeTail
  have returnedIp : (putCharExchange st).ip=158 := by change (putCharDispatch st).ip+1=158; rw [exchangeIp]; rfl
  have returnedCode : RuntimeCodeLoaded (putCharExchange st) := dispatchCode
  have exchangeSp : (putCharExchange st).regs .sp=st.regs .sp := by
    change (putCharDispatch st).regs .sp=st.regs .sp
    exact congrFun frame.registers .sp
  obtain ⟨returnAux,remaining,returnEqual,tail⟩ := put_char_until_cpu_head returnedCode .returned returnedIp
    (bounded_until_nonempty excluded (by rw [exchangeSp]; exact bounded) exchangeTail) exchangeTail
  have returnFixed : RuntimeCore.execute returnAux (putCharSiteInstruction .returned) 1 (putCharExchange st)=putCharReturn st := rfl
  simp only [putCharSiteLength] at tail
  rw [returnFixed] at tail
  have returned := put_char_return_execution code entry notCr world
  exact ⟨remaining,by omega,tail,returned.2.2.1,returned.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_bounded_until_entry_witness
#print axioms SectorLisp.X86.put_char_bounded_until_dispatch
#print axioms SectorLisp.X86.put_char_bounded_until_lf
#print axioms SectorLisp.X86.put_char_bounded_until_return
