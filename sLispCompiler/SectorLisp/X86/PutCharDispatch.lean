import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def putCharCompare (st : State) := execute (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 13))) 2 st
def putCharDispatch (st : State) := execute (.branch .equal (signedByte 246)) 2 (putCharCompare st)

structure PutCharDispatchPost (before out : State) : Prop where
  entry : out.ip = if readByteReg before .al = BitVec.ofNat 8 13 then 147 else 157
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : out.regs = before.regs
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem put_char_branch_frame (st : State) (displacementWord : Word) :
    let out := execute (.branch .equal displacementWord) 2 st
    out.memory=st.memory ∧ out.segments=st.segments ∧ out.regs=st.regs ∧ out.flags=st.flags := by
  by_cases taken : conditionHolds st.flags .equal = true
  · simp [execute,setIp,taken]
  · simp [execute,setIp,taken]

private theorem put_char_zero (st : State) :
    (putCharCompare st).flags.zero = true ↔ readByteReg st .al = BitVec.ofNat 8 13 := by
  change ((readByteReg st .al-BitVec.ofNat 8 13) == 0) = true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have bound := (readByteReg st .al).isLt
    simp only [BitVec.toNat_sub,show (BitVec.ofNat 8 13).toNat=13 from by decide,
      show (0 : Byte).toNat=0 from by decide] at numeric ⊢
    omega
  · intro equal
    rw [equal]
    decide

/-- Actual CMP AL,CR153 / JE155 uses signed displacement246. CR reaches
PutLf147; every other byte reaches XCHG157. Both branches preserve registers,
RAM and control flags, and their condition is derived from the actual AL. -/
theorem put_char_dispatch_execution {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip = 153) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (putCharDispatch st) ∧ BiosExecution 2 st (putCharDispatch st) world world [] ∧
      RuntimeCodeLoaded (putCharDispatch st) ∧ PutCharDispatchPost st (putCharDispatch st) ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → BiosExecution 2 st actual world world [] ∧
        RuntimeCodeLoaded actual ∧ PutCharDispatchPost st actual) := by
  have compareIp : (putCharCompare st).ip=155 := by change st.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have compareStep : FullCore.step st=some (putCharCompare st) := by
    apply FullCore.runtime_step_window (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 13))))
      (length := 2) code 153 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have branchStep : FullCore.step (putCharCompare st)=some (putCharDispatch st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (signedByte 246)))
      (length := 2) compareCode 155 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 2 st (putCharDispatch st) := .succ compareStep (.succ branchStep (.zero _))
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  have frame := put_char_branch_frame (putCharCompare st) (signedByte 246)
  have target : (putCharDispatch st).ip = if readByteReg st .al = BitVec.ofNat 8 13 then 147 else 157 := by
    by_cases opening : readByteReg st .al=BitVec.ofNat 8 13
    · have zero := (put_char_zero st).mpr opening
      unfold putCharDispatch
      simp only [execute,conditionHolds,zero,setIp,if_pos opening]
      rw [compareIp]
      rfl
    · have zero : (putCharCompare st).flags.zero=false := by
        cases flag : (putCharCompare st).flags.zero with
        | false => rfl
        | true => exact False.elim (opening ((put_char_zero st).mp flag))
      unfold putCharDispatch
      simp only [execute,conditionHolds,zero,setIp,if_neg opening]
      rw [compareIp]
      rfl
  have post : PutCharDispatchPost st (putCharDispatch st) :=
    ⟨target,frame.1,frame.2.1,frame.2.2.1,
      congrArg (fun flags => flags.direction) frame.2.2.2,
      congrArg (fun flags => flags.interrupt) frame.2.2.2,
      congrArg (fun flags => flags.trap) frame.2.2.2⟩
  have outCode : RuntimeCodeLoaded (putCharDispatch st) := by
    intro i inside
    simpa only [post.memory,post.segments] using code i inside
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,outCode,post,fun actual observed => by
    rw [ArchitectureCore.full_trace_exact full observed]
    exact ⟨bios,outCode,post⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_dispatch_execution
