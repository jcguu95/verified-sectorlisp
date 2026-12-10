import SectorLisp.X86.TokenByteDecision
import SectorLisp.X86.AssemblyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def getTokenLoopLook (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .look) 2 st
def getTokenLoopSpace (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .space) 2 (getTokenLoopLook st)
def getTokenLoopSkip (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .skip) 2 (getTokenLoopSpace st)

structure GetTokenLoopDispatchPost (before out : State) : Prop where
  entry : out.ip=if (readByteReg before .dl).toNat≤32 then 96 else 94
  character : readByteReg out .al=readByteReg before .dl
  accumulator : out.regs .ax=(getTokenLoopLook before).regs .ax
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

private theorem token_loop_branch_frame (st : State) (displacement : Word) :
    let out := execute (.branch .belowOrEqual displacement) 2 st
    out.memory=st.memory ∧ out.segments=st.segments ∧ out.regs=st.regs ∧ out.flags=st.flags := by
  by_cases taken : conditionHolds st.flags .belowOrEqual=true <;> simp [execute,setIp,taken]

/-- Actual88 MOVALDL /90CMP /92JBE chooses the store or no-store path.
DI is preserved, so a repeat iteration appends to the current prefix instead
of repeating the initial86 MOVDICX. Every three-step trace is exact. -/
theorem get_token_loop_dispatch_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=88)
    (world : BiosWorld) :
    ArchitectureCore.Steps 3 st (getTokenLoopSkip st) ∧ BiosExecution 3 st (getTokenLoopSkip st) world world [] ∧
      RuntimeCodeLoaded (getTokenLoopSkip st) ∧ GetTokenLoopDispatchPost st (getTokenLoopSkip st) ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual → actual=getTokenLoopSkip st ∧
        BiosExecution 3 st actual world world [] ∧ GetTokenLoopDispatchPost st actual) := by
  have lookIp : (getTokenLoopLook st).ip=90 := by change st.ip+2=90; rw [entry]; rfl
  have compareIp : (getTokenLoopSpace st).ip=92 := by change (getTokenLoopLook st).ip+2=92; rw [lookIp]; rfl
  have lookCode : RuntimeCodeLoaded (getTokenLoopLook st) := code
  have compareCode : RuntimeCodeLoaded (getTokenLoopSpace st) := lookCode
  have character : readByteReg (getTokenLoopLook st) .al=readByteReg st .dl := readByteReg_write_same st .al _
  have below : conditionHolds (getTokenLoopSpace st).flags .belowOrEqual=decide ((readByteReg st .dl).toNat≤32) := by
    change conditionHolds (byteAluFlags .cmp (readByteReg (getTokenLoopLook st) .al) (BitVec.ofNat 8 32) (getTokenLoopLook st).flags) .belowOrEqual=_
    rw [character]
    exact token_byte_cmp_below _ _ _
  have target : (getTokenLoopSkip st).ip=if (readByteReg st .dl).toNat≤32 then 96 else 94 := by
    change (execute (.branch .belowOrEqual (BitVec.ofNat 16 2)) 2 (getTokenLoopSpace st)).ip=_
    simp only [execute,below]
    rw [compareIp]
    by_cases space : (readByteReg st .dl).toNat≤32 <;> simp [space,setIp]
  have branchFrame := token_loop_branch_frame (getTokenLoopSpace st) (BitVec.ofNat 16 2)
  have branchRegisters : (getTokenLoopSkip st).regs=(getTokenLoopLook st).regs := branchFrame.2.2.1
  have lookRegisters : ∀ reg, reg ≠ .ax → (getTokenLoopLook st).regs reg=st.regs reg := by
    intro reg apart
    exact writeByteReg_other_word st .al _ reg apart
  have post : GetTokenLoopDispatchPost st (getTokenLoopSkip st) :=
    ⟨target,by unfold readByteReg; rw [branchRegisters]; exact character,
      congrFun branchFrame.2.2.1 .ax,branchFrame.1,branchFrame.2.1,
      (fun reg apart => (congrFun branchFrame.2.2.1 reg).trans (lookRegisters reg apart)),
      congrArg (fun flags => flags.direction) branchFrame.2.2.2,
      congrArg (fun flags => flags.interrupt) branchFrame.2.2.2,
      congrArg (fun flags => flags.trap) branchFrame.2.2.2⟩
  have outCode : RuntimeCodeLoaded (getTokenLoopSkip st) := by
    intro i inside
    rw [post.memory,post.segments]
    exact code i inside
  have runtime : RuntimeCore.Steps 3 st (getTokenLoopSkip st) :=
    .succ ⟨false,get_token_site_step code .look entry false⟩
      (.succ ⟨false,get_token_site_step lookCode .space lookIp false⟩
        (.succ ⟨false,get_token_site_step compareCode .skip compareIp false⟩ (.zero _)))
  have bios := bios_execution_base_steps runtime world
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios,outCode,post,?_⟩
  intro actual observed
  have same : actual=getTokenLoopSkip st := by
    cases observed with
    | succ first tail =>
      obtain ⟨firstAux,same⟩ := get_token_site_actual code .look entry first
      have fixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .look) 2 st=getTokenLoopLook st := rfl
      simp only [getTokenSiteLength] at same
      rw [fixed] at same
      cases same
      cases tail with
      | succ second rest =>
        obtain ⟨secondAux,same⟩ := get_token_site_actual lookCode .space lookIp second
        have fixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .space) 2 (getTokenLoopLook st)=getTokenLoopSpace st := rfl
        simp only [getTokenSiteLength] at same
        rw [fixed] at same
        cases same
        cases rest with
        | succ third final =>
          obtain ⟨thirdAux,same⟩ := get_token_site_actual compareCode .skip compareIp third
          have fixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .skip) 2 (getTokenLoopSpace st)=getTokenLoopSkip st := rfl
          simp only [getTokenSiteLength] at same
          rw [fixed] at same
          cases final
          exact same
  exact ⟨same,by rw [same]; exact bios,by rw [same]; exact post⟩

theorem get_token_loop_dispatch_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : GetTokenLoopDispatchPost before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(post.registers .bp (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (post.registers .cx (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_dispatch_execution
#print axioms SectorLisp.X86.get_token_loop_dispatch_eval_memory
