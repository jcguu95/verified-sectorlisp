import SectorLisp.X86.PutCharUntilHeads
import SectorLisp.X86.GetTokenUntilDispatch
import SectorLisp.X86.PutCharReturn
import SectorLisp.X86.PutLf

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract the actual153 CMP/155 JE pair from a first-stop execution, preserving
its remaining events/world and deriving the branch's complete read-only frame. -/
theorem put_char_until_dispatch {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (finish : out.ip=118)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=2+remaining ∧ BiosExecutionUntil halt remaining (putCharDispatch st) out world after events ∧
      RuntimeCodeLoaded (putCharDispatch st) ∧ PutCharDispatchPost st (putCharDispatch st) := by
  have compareIp : (putCharCompare st).ip=155 := by change st.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := put_char_until_cpu_head code .compare entry
    (token_until_before_stop entry (by decide) finish run) run
  have firstFixed : RuntimeCore.execute firstAux (putCharSiteInstruction .compare) 2 st=putCharCompare st := rfl
  simp only [putCharSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ := put_char_until_cpu_head compareCode .branch compareIp
    (token_until_before_stop compareIp (by decide) finish firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (putCharSiteInstruction .branch) 2 (putCharCompare st)=putCharDispatch st := rfl
  simp only [putCharSiteLength] at tail
  rw [secondFixed] at tail
  have dispatch := put_char_dispatch_execution code entry world
  exact ⟨remaining,by omega,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩

/-- Extract the actual XOR AL,7 at147 and its permitted AF, keeping the first-stop
remaining run at149. CR-to-LF meaning is supplied by put_lf_character when
the actual preceding branch establishes AL13. -/
theorem put_char_until_lf {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=147) (finish : out.ip=118)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ auxiliary remaining, count=1+remaining ∧ BiosExecutionUntil halt remaining (putLfState auxiliary st) out world after events ∧
      (putLfState auxiliary st).ip=149 ∧ RuntimeCodeLoaded (putLfState auxiliary st) := by
  obtain ⟨auxiliary,remaining,equal,tail⟩ := put_char_until_cpu_head code .lf entry
    (token_until_before_stop entry (by decide) finish run) run
  have fixed : RuntimeCore.execute auxiliary (putCharSiteInstruction .lf) 2 st=putLfState auxiliary st := rfl
  simp only [putCharSiteLength] at tail
  rw [fixed] at tail
  have lf := (put_lf_execution code entry world).1 auxiliary
  exact ⟨auxiliary,remaining,by omega,tail,lf.2.2.1,lf.2.2.2⟩

/-- Invert the complete non-CR153→actual caller suffix. The first-stop trace
supplies CMP/JE/XCHG/RET; no desired caller IP or returned AX is an input.
The existing instruction proof attaches the real register/stack/RAM frame. -/
theorem put_char_until_return {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (finish : out.ip=118)
    (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=4+remaining ∧ BiosExecutionUntil halt remaining (putCharReturn st) out world after events ∧
      RuntimeCodeLoaded (putCharReturn st) ∧ PutCharReturnPost st (putCharReturn st) := by
  obtain ⟨dispatchCount,dispatchEqual,dispatchTail,dispatchCode,frame⟩ := put_char_until_dispatch code entry finish run
  have exchangeIp : (putCharDispatch st).ip=157 := by simpa only [if_neg notCr] using frame.entry
  obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := put_char_until_cpu_head dispatchCode .exchange exchangeIp
    (token_until_before_stop exchangeIp (by decide) finish dispatchTail) dispatchTail
  have exchangeFixed : RuntimeCore.execute exchangeAux (putCharSiteInstruction .exchange) 1 (putCharDispatch st)=putCharExchange st := rfl
  simp only [putCharSiteLength] at exchangeTail
  rw [exchangeFixed] at exchangeTail
  have returnedIp : (putCharExchange st).ip=158 := by change (putCharDispatch st).ip+1=158; rw [exchangeIp]; rfl
  have returnedCode : RuntimeCodeLoaded (putCharExchange st) := dispatchCode
  obtain ⟨returnAux,remaining,returnEqual,tail⟩ := put_char_until_cpu_head returnedCode .returned returnedIp
    (token_until_before_stop returnedIp (by decide) finish exchangeTail) exchangeTail
  have returnFixed : RuntimeCore.execute returnAux (putCharSiteInstruction .returned) 1 (putCharExchange st)=putCharReturn st := rfl
  simp only [putCharSiteLength] at tail
  rw [returnFixed] at tail
  have returned := put_char_return_execution code entry notCr world
  exact ⟨remaining,by omega,tail,returned.2.2.1,returned.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_until_dispatch
#print axioms SectorLisp.X86.put_char_until_lf
#print axioms SectorLisp.X86.put_char_until_return
