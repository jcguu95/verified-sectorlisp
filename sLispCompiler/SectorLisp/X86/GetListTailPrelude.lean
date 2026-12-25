import SectorLisp.X86.GetListSites
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def getListSaveHead (st : State) := execute (.push (.reg .ax)) 1 st
def getListTailCall (st : State) := execute (.callRelative (BitVec.ofNat 16 65522)) 3 (getListSaveHead st)

/-- Both real setup instructions preserve all registers except SP and every
segment/control flag. The two saved stack words retain their exact values. -/
theorem get_list_tail_prep_registers (st : State) :
    (getListTailCall st).regs .sp=st.regs .sp-2-2 ∧
    (∀ reg, reg≠.sp → (getListTailCall st).regs reg=st.regs reg) ∧
    (getListTailCall st).segments=st.segments ∧ (getListTailCall st).flags=st.flags := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro reg notSp
  simp [getListTailCall,getListSaveHead,execute,setReg,setIp,storeWord,setMemory,readOperand,notSp]

private theorem get_list_tail_prep_ips {st : State} (entry : st.ip=298) :
    (getListSaveHead st).ip=299 ∧ (getListTailCall st).ip=288 := by
  constructor
  · change st.ip+1=299
    rw [entry]
    rfl
  · change st.ip+1+3+BitVec.ofNat 16 65522=288
    rw [entry]
    rfl

/-- Actual298 PUSH AX and299 CALL GetList. Initial stack bounds establish
code/heap separation for both real stores, including the decremented callee
slot. No recursive GetList result or successful post is supplied. -/
theorem get_list_tail_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (code : RuntimeCodeLoaded st) (entry : st.ip=298)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 516≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (getListTailCall st) ∧ BiosExecution 2 st (getListTailCall st) world world [] ∧
      MachineHeap (getListTailCall st) heap next ∧ RuntimeCodeLoaded (getListTailCall st) ∧
      (getListTailCall st).ip=288 ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → actual=getListTailCall st) := by
  have pushLayout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have savedHeap := pairlis_push_heap rep pushLayout (.reg .ax) 1
  have savedCode := push_runtime_loaded code pushLayout (.reg .ax) 1
  have savedStack : (getListSaveHead st).regs .sp=st.regs .sp-2 := rfl
  have savedNat : ((getListSaveHead st).regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [savedStack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have callLayout : StackWordLayout (getListSaveHead st) ((getListSaveHead st).regs .sp-2) :=
    stack_decrement_layout (st := getListSaveHead st) cs ss 2 (by rw [savedNat]; omega) (by rw [savedNat]; omega)
  have calledHeap := pairlis_call_heap savedHeap callLayout (BitVec.ofNat 16 65522) 3
  have calledCode := call_runtime_loaded savedCode callLayout (BitVec.ofNat 16 65522) 3
  have ips := get_list_tail_prep_ips entry
  have runtime : RuntimeCore.Steps 2 st (getListTailCall st) :=
    .succ ⟨false,get_list_site_step code .saveHead entry false⟩
      (.succ ⟨false,get_list_site_step savedCode .tailCall ips.1 false⟩ (.zero _))
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios_execution_base_steps runtime world,calledHeap,calledCode,ips.2,?_⟩
  intro actual observed
  cases observed with
  | succ first rest =>
    obtain ⟨firstAux,firstSame⟩ := get_list_site_actual code .saveHead entry first
    have fixed : RuntimeCore.execute firstAux (getListSiteInstruction .saveHead) 1 st=getListSaveHead st := rfl
    simp only [getListSiteLength] at firstSame
    rw [fixed] at firstSame
    cases firstSame
    cases rest with
    | succ second final =>
      obtain ⟨secondAux,secondSame⟩ := get_list_site_actual savedCode .tailCall ips.1 second
      have fixed : RuntimeCore.execute secondAux (getListSiteInstruction .tailCall) 3 (getListSaveHead st)=getListTailCall st := rfl
      simp only [getListSiteLength] at secondSame
      change _=RuntimeCore.execute secondAux (getListSiteInstruction .tailCall) 3 (getListSaveHead st) at secondSame
      rw [fixed] at secondSame
      cases final
      exact secondSame

/-- The two real stores are the head result at SP−2 and next-IP302 at SP−4. -/
theorem get_list_tail_prep_memory {st : State} (entry : st.ip=298) :
    (getListTailCall st).memory=write16 (write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (st.regs .ax))
      (physical (st.segments .ss) (st.regs .sp-2-2)) 302 := by
  simp [getListTailCall,getListSaveHead,execute,setReg,setIp,storeWord,setMemory,readOperand,entry]

/-- The recursive GetList return word is the actual299+3. -/
theorem get_list_tail_prep_return {st : State} (entry : st.ip=298) :
    loadWord (getListTailCall st) .ss ((getListTailCall st).regs .sp)=302 := by
  change read16 (write16 (getListSaveHead st).memory
    (physical ((getListSaveHead st).segments .ss) ((getListSaveHead st).regs .sp-2))
    ((getListSaveHead st).ip+3))
    (physical ((getListSaveHead st).segments .ss) ((getListSaveHead st).regs .sp-2))=302
  rw [write16_at,(get_list_tail_prep_ips entry).1]
  rfl

/-- No modular wrap occurs under the explicit initial lower stack bound. -/
theorem get_list_tail_prep_stack_nat {st : State} (lower : 4≤(st.regs .sp).toNat) :
    ((getListTailCall st).regs .sp).toNat=(st.regs .sp).toNat-4 := by
  rw [(get_list_tail_prep_registers st).1]
  have first : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have second : (st.regs .sp-2-2).toNat=(st.regs .sp-2).toNat-2 :=
    word_decrement_toNat (st.regs .sp-2) 2 (by rw [first]; omega)
  rw [second,first]
  omega

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_tail_prep_registers
#print axioms SectorLisp.X86.get_list_tail_prep_execution
#print axioms SectorLisp.X86.get_list_tail_prep_memory
#print axioms SectorLisp.X86.get_list_tail_prep_return
#print axioms SectorLisp.X86.get_list_tail_prep_stack_nat
