import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def putCharRequestState (st : State) : State :=
  RuntimeCore.execute false (.moveByte (.reg .ah) (.immediate (BitVec.ofNat 8 14))) 2 st

/-- Actual MOV AH,0Eh preserves the submitted AL and both page/color bytes.
No rendered character or firmware preservation is inferred here. -/
theorem put_char_request_frame (st : State) :
    readByteReg (putCharRequestState st) .ah=BitVec.ofNat 8 14 ∧
      teletypeRequest (putCharRequestState st)=teletypeRequest st ∧
      (putCharRequestState st).memory=st.memory ∧
      (putCharRequestState st).segments=st.segments ∧
      (putCharRequestState st).flags=st.flags ∧
      (∀ reg, reg ≠ .ax → (putCharRequestState st).regs reg=st.regs reg) := by
  have high : readByteReg (putCharRequestState st) .ah=BitVec.ofNat 8 14 := by
    change readByteReg (writeByteReg st .ah (BitVec.ofNat 8 14)) .ah=BitVec.ofNat 8 14
    exact readByteReg_write_same _ _ _
  have low : readByteReg (putCharRequestState st) .al=readByteReg st .al := by
    change readByteReg (writeByteReg st .ah (BitVec.ofNat 8 14)) .al=readByteReg st .al
    exact readByteReg_write_paired st .ah _
  have regs : ∀ reg, reg ≠ .ax → (putCharRequestState st).regs reg=st.regs reg := by
    intro reg apart
    exact writeByteReg_other_word st .ah _ reg apart
  have request : teletypeRequest (putCharRequestState st)=teletypeRequest st := by
    unfold teletypeRequest
    congr 1
    · exact low
    · change BitVec.ofNat 8 (((putCharRequestState st).regs .bx).toNat/256)=_
      rw [regs .bx (by decide)]
    · change BitVec.ofNat 8 (((putCharRequestState st).regs .bx).toNat/1)=_
      rw [regs .bx (by decide)]
  exact ⟨high,request,rfl,rfl,rfl,regs⟩

/-- Fixed-image byte B4 0E reaches the actual INT10 site151. Every
architectural step at149 has the same result, independently of AF choice. -/
theorem put_char_entry_execution {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=149) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (putCharRequestState st) ∧
      BiosExecution 1 st (putCharRequestState st) world world [] ∧
      (putCharRequestState st).ip=151 ∧ RuntimeCodeLoaded (putCharRequestState st) ∧
      (∀ actual, ArchitectureCore.Step st actual → actual=putCharRequestState st) := by
  have stepped := RuntimeCore.runtime_operand_site code .at149 entry false
  have cpu : RuntimeCore.Steps 1 st (putCharRequestState st) := .succ ⟨false,stepped⟩ (.zero _)
  have bytes : ∀ suffix : List Nat,
      RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (149+i))++suffix)=
        some (.moveByte (.reg .ah) (.immediate (BitVec.ofNat 8 14)),2) := by
    intro suffix
    cases suffix <;> rfl
  have consumed := fetch_runtime_prefix code 149 2 entry (by decide) (by decide)
  have decoded := bytes ((fetch st).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  refine ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,?_,code,?_⟩
  · change st.ip+2=151
    rw [entry]
    rfl
  · intro actual observed
    obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded observed
    exact Option.some.inj (transition.symm.trans (RuntimeCore.runtime_operand_site code .at149 entry auxiliary))

/-- The INT vector is decoded from fixed bytes, while its service function
comes from the actual preceding MOV. Actual firmware execution is separate. -/
theorem put_char_interrupt_request {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=149) :
    ArchitectureCore.decode (fetch (putCharRequestState st))=some (.interrupt (BitVec.ofNat 8 16),2) ∧
      readByteReg (putCharRequestState st) .ah=BitVec.ofNat 8 14 := by
  have at : (putCharRequestState st).ip=151 := by change st.ip+2=151; rw [entry]; rfl
  have consumed := fetch_runtime_prefix (st := putCharRequestState st) code 151 2 at (by decide) (by decide)
  have certificate : ∀ suffix : List Nat,
      ArchitectureCore.decode ((List.range 2).map (fun i => binaryByte (151+i))++suffix)=
        some (.interrupt (BitVec.ofNat 8 16),2) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := certificate ((fetch (putCharRequestState st)).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  exact ⟨decoded,(put_char_request_frame st).1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_request_frame
#print axioms SectorLisp.X86.put_char_entry_execution
#print axioms SectorLisp.X86.put_char_interrupt_request
