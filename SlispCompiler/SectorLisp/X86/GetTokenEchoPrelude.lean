import SectorLisp.X86.PairlisFrames
import SectorLisp.X86.GetTokenSites

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def getTokenCache (st : State) := execute (.mov (.reg .bp) (.reg .ax)) 2 st
def getTokenEchoCall (st : State) := execute (.callRelative (BitVec.ofNat 16 44)) 3 (getTokenCache st)

/-- Cache is updated from the actual keyboard-return AX word. It is not
computed from a chosen token/Lisp output or assumed firmware result. -/
def getTokenEchoState (semantic : AssemblyLisp.EvalState) (before : State) : AssemblyLisp.EvalState :=
  {semantic with cache := before.regs .ax}

theorem get_token_echo_registers (st : State) :
    (getTokenEchoCall st).regs .sp=st.regs .sp-2 ∧ (getTokenEchoCall st).regs .bp=st.regs .ax ∧
      (∀ reg, reg ≠ .sp → reg ≠ .bp → (getTokenEchoCall st).regs reg=st.regs reg) ∧
      (getTokenEchoCall st).segments=st.segments ∧ (getTokenEchoCall st).flags=st.flags := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro reg notSp notBp
  simp [getTokenEchoCall,getTokenCache,SectorLisp.X86.execute,readOperand,writeOperand,
    setReg,setIp,storeWord,setMemory,notSp,notBp]

theorem get_token_echo_memory {st : State} (entry : st.ip=100) :
    (getTokenEchoCall st).memory=write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) 105 := by
  simp only [getTokenEchoCall,getTokenCache,SectorLisp.X86.execute,readOperand,writeOperand,
    setReg,setIp,storeWord,setMemory]
  rw [entry]
  rfl

/-- Actual100 MOVBPAX and102 CALL44 reach PutChar149 with the true return105.
Stack/code/heap preservation follows from the real CALL store. This is the
echo entry, not a completed BIOS output or returned GetToken state. -/
theorem get_token_echo_prelude_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (code : RuntimeCodeLoaded st) (entry : st.ip=100)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (getTokenEchoCall st) ∧ BiosExecution 2 st (getTokenEchoCall st) world world [] ∧
      MachineHeap (getTokenEchoCall st) heap next ∧ RuntimeCodeLoaded (getTokenEchoCall st) ∧
      (getTokenEchoCall st).ip=149 ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → actual=getTokenEchoCall st ∧ BiosExecution 2 st actual world world []) := by
  have cacheHeap : MachineHeap (getTokenCache st) heap next :=
    ⟨rep.ds,rep.capacity,rep.frontier,rep.domain,rep.children,rep.encoded⟩
  have cacheCode : RuntimeCodeLoaded (getTokenCache st) := code
  have cacheIp : (getTokenCache st).ip=102 := by change st.ip+2=102; rw [entry]; rfl
  have layout : StackWordLayout (getTokenCache st) ((getTokenCache st).regs .sp-2) :=
    stack_decrement_layout (st := getTokenCache st) cs ss 2 (by change 512+2 ≤ (st.regs .sp).toNat; omega) upper
  have calledHeap := pairlis_call_heap cacheHeap layout (BitVec.ofNat 16 44) 3
  have calledCode := call_runtime_loaded cacheCode layout (BitVec.ofNat 16 44) 3
  have calledIp : (getTokenEchoCall st).ip=149 := by
    change (getTokenCache st).ip+3+BitVec.ofNat 16 44=149
    rw [cacheIp]
    rfl
  have first : FullCore.step st=some (getTokenCache st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .bp) (.reg .ax)))
      (length := 2) code 100 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (getTokenCache st)=some (getTokenEchoCall st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 44)))
      (length := 3) cacheCode 102 3 cacheIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 2 st (getTokenEchoCall st) := .succ first (.succ second (.zero _))
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,calledHeap,calledCode,calledIp,fun actual observed => by
    have same := ArchitectureCore.full_trace_exact full observed
    exact ⟨same,by rw [same]; exact bios⟩⟩

/-- Exact two-byte CALL save interval, separate from all upper heap/token
bytes and caller words. The source of the return word is the actual IP. -/
theorem get_token_echo_byte_frame {st : State} (entry : st.ip=100) (ss : st.segments .ss=0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768) {point : Address}
    (outside : point.toNat<31744+((st.regs .sp).toNat-2) ∨ 31744+(st.regs .sp).toNat≤point.toNat) :
    (getTokenEchoCall st).memory point=st.memory point := by
  have offset : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have target : (physical (st.segments .ss) (st.regs .sp-2)).toNat=31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [get_token_echo_memory entry]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [target]; omega) (by rw [target]; omega) (by rw [target]; omega) outside

theorem get_token_echo_return_word {st : State} (entry : st.ip=100) :
    loadWord (getTokenEchoCall st) .ss ((getTokenEchoCall st).regs .sp)=105 := by
  unfold loadWord
  rw [(get_token_echo_registers st).1,(get_token_echo_registers st).2.2.2.1,get_token_echo_memory entry]
  exact write16_at _ _ _

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_echo_registers
#print axioms SectorLisp.X86.get_token_echo_memory
#print axioms SectorLisp.X86.get_token_echo_prelude_execution
#print axioms SectorLisp.X86.get_token_echo_byte_frame
#print axioms SectorLisp.X86.get_token_echo_return_word
