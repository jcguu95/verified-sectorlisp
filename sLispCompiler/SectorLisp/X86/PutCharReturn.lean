import SectorLisp.X86.PutCharDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def putCharExchange (st : State) := execute (.xchgReg .ax .dx) 1 (putCharDispatch st)
def putCharReturn (st : State) := execute .ret 1 (putCharExchange st)

structure PutCharReturnPost (before out : State) : Prop where
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  accumulator : out.regs .ax=before.regs .dx
  lookahead : out.regs .dx=before.regs .ax
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- Non-CR suffix153→actual caller executes CMP, JE, XCHG DX/AX and RET.
The old DX becomes AX, while echoed AX becomes the new DX lookahead. CR is
handled by the separate PutLf path, not assumed impossible globally. -/
theorem put_char_return_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=153)
    (notCr : readByteReg st .al ≠ BitVec.ofNat 8 13) (world : BiosWorld) :
    ArchitectureCore.Steps 4 st (putCharReturn st) ∧ BiosExecution 4 st (putCharReturn st) world world [] ∧
      RuntimeCodeLoaded (putCharReturn st) ∧ PutCharReturnPost st (putCharReturn st) ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual → actual=putCharReturn st ∧
        BiosExecution 4 st actual world world [] ∧ PutCharReturnPost st actual) := by
  have dispatch := put_char_dispatch_execution code entry world
  have post := dispatch.2.2.2.1
  have compareIp : (putCharCompare st).ip=155 := by change st.ip+2=155; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (putCharCompare st) := code
  have exchangeIp : (putCharDispatch st).ip=157 := by simpa only [if_neg notCr] using post.entry
  have exchangeCode := dispatch.2.2.1
  have retIp : (putCharExchange st).ip=158 := by change (putCharDispatch st).ip+1=158; rw [exchangeIp]; rfl
  have retCode : RuntimeCodeLoaded (putCharExchange st) := exchangeCode
  have first : FullCore.step st=some (putCharCompare st) := by
    apply FullCore.runtime_step_window (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 13))))
      (length := 2) code 153 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (putCharCompare st)=some (putCharDispatch st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (signedByte 246)))
      (length := 2) compareCode 155 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (putCharDispatch st)=some (putCharExchange st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .dx))
      (length := 1) exchangeCode 157 1 exchangeIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourth : FullCore.step (putCharExchange st)=some (putCharReturn st) := by
    apply FullCore.runtime_step_window (instruction := .core .ret)
      (length := 1) retCode 158 1 retIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 4 st (putCharReturn st) := .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  have other : ∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → (putCharReturn st).regs reg=st.regs reg := by
    intro reg notAx notDx notSp
    simp only [putCharReturn,putCharExchange,execute,setReg,setIp,if_neg notAx,if_neg notDx,if_neg notSp]
    exact congrFun post.registers reg
  have returned : (putCharReturn st).ip=loadWord st .ss (st.regs .sp) := by
    change loadWord (putCharExchange st) .ss ((putCharExchange st).regs .sp)=_
    have stack : (putCharExchange st).regs .sp=(putCharDispatch st).regs .sp := by
      simp [putCharExchange,execute,setReg,setIp]
    rw [stack]
    change loadWord (putCharDispatch st) .ss ((putCharDispatch st).regs .sp)=_
    unfold loadWord
    rw [post.memory,post.segments,post.registers]
  have ax : (putCharReturn st).regs .ax=st.regs .dx := by
    simp [putCharReturn,putCharExchange,execute,setReg,setIp,post.registers]
  have dx : (putCharReturn st).regs .dx=st.regs .ax := by
    simp [putCharReturn,putCharExchange,execute,setReg,setIp,post.registers]
  have output : PutCharReturnPost st (putCharReturn st) :=
    ⟨returned,by change (putCharDispatch st).regs .sp+2=st.regs .sp+2; rw [post.registers],ax,dx,
      post.memory,post.segments,other,post.direction,post.interrupt,post.trap⟩
  have outCode : RuntimeCodeLoaded (putCharReturn st) := retCode
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,outCode,output,fun actual observed => by
    have same := ArchitectureCore.full_trace_exact full observed
    refine ⟨same,?_,?_⟩
    all_goals rw [same]
    · exact bios
    · exact output⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_return_execution
