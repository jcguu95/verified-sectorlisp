import SectorLisp.X86.GetObjectCallerDepth
import SectorLisp.X86.PutCharUntilHeads
import SectorLisp.X86.PutCharReturn
import SectorLisp.X86.PutLf

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem caller_output_step {st : State} (code : RuntimeCodeLoaded st) (site : PutCharSite)
    (entry : st.ip=BitVec.ofNat 16 (putCharSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (putCharSiteInstruction site) (putCharSiteLength site) st) := by
  refine ⟨auxiliary,?_⟩
  simp [RuntimeCore.stepWithAuxiliary,put_char_trace_decode code site entry]

/-- Actual output CPU suffixes before a READ caller marker. Local internal
SP/IP guards replace all successful endpoint118 premises; XOR extracts its
actual permitted AF, while RET uses actual RAM and restores one save depth. -/
theorem put_char_caller_until_dispatch {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) 2 st (putCharDispatch st) world world [] ∧ BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharDispatch st) out world after events ∧
      RuntimeCodeLoaded (putCharDispatch st) ∧ PutCharDispatchPost st (putCharDispatch st) := by
  have compareIp : (putCharCompare st).ip=155 := by change st.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareStack : (putCharCompare st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := stack
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ := put_char_until_cpu_head code .compare entry
    (get_object_internal_marker_count entry (by decide) bounded stack run) run
  have firstFixed : RuntimeCore.execute firstAux (putCharSiteInstruction .compare) 2 st=putCharCompare st := rfl
  simp only [putCharSiteLength] at firstTail
  rw [firstFixed] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ := put_char_until_cpu_head compareCode .branch compareIp
    (get_object_internal_marker_count compareIp (by decide) bounded compareStack firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (putCharSiteInstruction .branch) 2 (putCharCompare st)=putCharDispatch st := rfl
  simp only [putCharSiteLength] at tail
  rw [secondFixed] at tail
  have dispatch := put_char_dispatch_execution code entry world
  have firstStep : RuntimeCore.Step st (putCharCompare st) := caller_output_step code .compare entry false
  have secondStep : RuntimeCore.Step (putCharCompare st) (putCharDispatch st) :=
    caller_output_step compareCode .branch compareIp false
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) 2 st (putCharDispatch st) world world [] :=
    .cpu (get_object_internal_marker_active entry (by decide) bounded stack) firstStep
      (.cpu (get_object_internal_marker_active compareIp (by decide) bounded compareStack) secondStep (.zero _ _))
  exact ⟨remaining,by omega,prefixRun,tail,dispatch.2.2.1,dispatch.2.2.2.1⟩

/-- Extract the actual XOR AL,7 at147 and its permitted AF, keeping the first-stop
remaining run at149. CR-to-LF meaning is supplied by put_lf_character when
the actual preceding branch establishes AL13. -/
theorem put_char_caller_until_lf {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=147) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=1+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) 1 st (putLfState auxiliary st) world world [] ∧ BiosExecutionUntil (getObjectScanOrCaller original) remaining (putLfState auxiliary st) out world after events ∧
      (putLfState auxiliary st).ip=149 ∧ RuntimeCodeLoaded (putLfState auxiliary st) := by
  obtain ⟨auxiliary,remaining,equal,tail⟩ := put_char_until_cpu_head code .lf entry
    (get_object_internal_marker_count entry (by decide) bounded stack run) run
  have fixed : RuntimeCore.execute auxiliary (putCharSiteInstruction .lf) 2 st=putLfState auxiliary st := rfl
  simp only [putCharSiteLength] at tail
  rw [fixed] at tail
  have lf := (put_lf_execution code entry world).1 auxiliary
  have firstStep : RuntimeCore.Step st (putLfState auxiliary st) := caller_output_step code .lf entry auxiliary
  exact ⟨auxiliary,remaining,by omega,
    bios_prefix_cpu_one (get_object_internal_marker_active entry (by decide) bounded stack) firstStep world,
    tail,lf.2.2.1,lf.2.2.2⟩

/-- Invert the complete non-CR153→actual caller suffix. The first-stop trace
supplies CMP/JE/XCHG/RET; no desired caller IP or returned AX is an input.
The existing instruction proof attaches the real register/stack/RAM frame. -/
theorem put_char_caller_until_return {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=153) (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth)
    (saved : 2≤depth) (notCr : readByteReg st .al≠BitVec.ofNat 8 13)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ remaining : Nat, count=4+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) 4 st (putCharReturn st) world world [] ∧ BiosExecutionUntil (getObjectScanOrCaller original) remaining (putCharReturn st) out world after events ∧
      RuntimeCodeLoaded (putCharReturn st) ∧ PutCharReturnPost st (putCharReturn st) ∧
      (putCharReturn st).regs .sp=original.regs .sp-BitVec.ofNat 16 (depth-2) ∧
      ¬internCallerBoundary original (putCharReturn st) := by
  obtain ⟨dispatchCount,dispatchEqual,dispatchPrefix,dispatchTail,dispatchCode,frame⟩ :=
    put_char_caller_until_dispatch code entry bounded stack run
  have exchangeIp : (putCharDispatch st).ip=157 := by simpa only [if_neg notCr] using frame.entry
  have dispatchStack : (putCharDispatch st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth :=
    (congrFun frame.registers .sp).trans stack
  obtain ⟨exchangeAux,exchangeCount,exchangeEqual,exchangeTail⟩ := put_char_until_cpu_head dispatchCode .exchange exchangeIp
    (get_object_internal_marker_count exchangeIp (by decide) bounded dispatchStack dispatchTail) dispatchTail
  have exchangeFixed : RuntimeCore.execute exchangeAux (putCharSiteInstruction .exchange) 1 (putCharDispatch st)=putCharExchange st := rfl
  simp only [putCharSiteLength] at exchangeTail
  rw [exchangeFixed] at exchangeTail
  have returnedIp : (putCharExchange st).ip=158 := by change (putCharDispatch st).ip+1=158; rw [exchangeIp]; rfl
  have returnedCode : RuntimeCodeLoaded (putCharExchange st) := dispatchCode
  have exchangeStack : (putCharExchange st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := dispatchStack
  obtain ⟨returnAux,remaining,returnEqual,tail⟩ := put_char_until_cpu_head returnedCode .returned returnedIp
    (get_object_internal_marker_count returnedIp (by decide) bounded exchangeStack exchangeTail) exchangeTail
  have returnFixed : RuntimeCore.execute returnAux (putCharSiteInstruction .returned) 1 (putCharExchange st)=putCharReturn st := rfl
  simp only [putCharSiteLength] at tail
  rw [returnFixed] at tail
  have returned := put_char_return_execution code entry notCr world
  have post := returned.2.2.2.1
  have afterStack : (putCharReturn st).regs .sp=original.regs .sp-BitVec.ofNat 16 (depth-2) := by
    rw [post.stack,stack]
    change original.regs .sp-BitVec.ofNat 16 depth+BitVec.ofNat 16 2=original.regs .sp-BitVec.ofNat 16 (depth-2)
    apply BitVec.eq_of_toNat_eq
    have bound := (original.regs .sp).isLt
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have exchangeStep : RuntimeCore.Step (putCharDispatch st) (putCharExchange st) :=
    caller_output_step dispatchCode .exchange exchangeIp false
  have returnStep : RuntimeCore.Step (putCharExchange st) (putCharReturn st) :=
    caller_output_step returnedCode .returned returnedIp false
  have tailPrefix : BiosExecutionPrefix (getObjectScanOrCaller original) 2 (putCharDispatch st)
      (putCharReturn st) world world [] :=
    .cpu (get_object_internal_marker_active exchangeIp (by decide) bounded dispatchStack) exchangeStep
      (.cpu (get_object_internal_marker_active returnedIp (by decide) bounded exchangeStack) returnStep (.zero _ _))
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) 4 st (putCharReturn st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append dispatchPrefix tailPrefix
  exact ⟨remaining,by omega,prefixRun,tail,returned.2.2.1,post,afterStack,
    get_object_internal_depth_active (depth := depth-2) (by omega) afterStack⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.put_char_caller_until_dispatch
#print axioms SectorLisp.X86.put_char_caller_until_lf
#print axioms SectorLisp.X86.put_char_caller_until_return
