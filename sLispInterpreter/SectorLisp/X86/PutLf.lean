import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def putLfState (auxiliary : Bool) (st : State) :=
  LogicCore.execute auxiliary (.xorByteImmediate .al (BitVec.ofNat 8 7)) 2 st

/-- Real XOR AL,7 transforms CR13 to LF10, retaining AH. Its undefined AF
choice is independent of the preceding BIOS call and later MOV AH. -/
theorem put_lf_character {st : State} (auxiliary : Bool) (cr : readByteReg st .al=BitVec.ofNat 8 13) :
    readByteReg (putLfState auxiliary st) .al=BitVec.ofNat 8 10 ∧
      readByteReg (putLfState auxiliary st) .ah=readByteReg st .ah := by
  have low : readByteReg (putLfState auxiliary st) .al=
      readByteReg st .al ^^^ BitVec.ofNat 8 7 := readByteReg_write_same st .al _
  have high : readByteReg (putLfState auxiliary st) .ah=readByteReg st .ah :=
    readByteReg_write_paired st .al _
  refine ⟨?_,high⟩
  rw [low,cr]
  rfl

theorem put_lf_frame (st : State) (auxiliary : Bool) :
    (putLfState auxiliary st).memory=st.memory ∧ (putLfState auxiliary st).segments=st.segments ∧
      (∀ reg, reg ≠ .ax → (putLfState auxiliary st).regs reg=st.regs reg) ∧
      (putLfState auxiliary st).flags.direction=st.flags.direction ∧
      (putLfState auxiliary st).flags.interrupt=st.flags.interrupt ∧
      (putLfState auxiliary st).flags.trap=st.flags.trap ∧
      (putLfState auxiliary st).flags.auxiliary=auxiliary := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  intro reg apart
  exact writeByteReg_other_word st .al _ reg apart

/-- Both AF choices execute the pinned instruction147 and reach PutChar149.
Every observed architectural step extracts its actual AF rather than fixing
one trace. Firmware/display behavior remains an independent obligation. -/
theorem put_lf_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=147)
    (world : BiosWorld) :
    (∀ auxiliary, ArchitectureCore.Steps 1 st (putLfState auxiliary st) ∧
      BiosExecution 1 st (putLfState auxiliary st) world world [] ∧
      (putLfState auxiliary st).ip=149 ∧ RuntimeCodeLoaded (putLfState auxiliary st)) ∧
      (∀ actual, ArchitectureCore.Step st actual → ∃ auxiliary, actual=putLfState auxiliary st) := by
  have step : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (putLfState auxiliary st) := by
    intro auxiliary
    exact RuntimeCore.base_step_auxiliary (LogicCore.runtime_logic_site code .at147 entry auxiliary)
  refine ⟨?_,?_⟩
  · intro auxiliary
    have cpu : RuntimeCore.Steps 1 st (putLfState auxiliary st) := .succ ⟨auxiliary,step auxiliary⟩ (.zero _)
    exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,
      by change st.ip+2=149; rw [entry]; rfl,code⟩
  · intro actual observed
    have consumed := fetch_runtime_prefix code 147 2 entry (by decide) (by decide)
    have certificate : ∀ suffix : List Nat,
        RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (147+i))++suffix)=
          some (.base (.xorByteImmediate .al (BitVec.ofNat 8 7)),2) := by
      intro suffix
      cases suffix <;> rfl
    have decoded := certificate ((fetch st).drop 2)
    rw [← consumed,List.take_append_drop] at decoded
    obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded observed
    exact ⟨auxiliary,Option.some.inj (transition.symm.trans (step auxiliary))⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_lf_character
#print axioms SectorLisp.X86.put_lf_frame
#print axioms SectorLisp.X86.put_lf_execution
