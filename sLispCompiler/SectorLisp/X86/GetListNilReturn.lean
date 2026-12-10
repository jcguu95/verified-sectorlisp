import SectorLisp.X86.GetListSites
import SectorLisp.X86.BuiltinReturnPost
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def getListNilValue (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (getListSiteInstruction .nilValue) 2 st

def getListNilReturn (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute false (getListSiteInstruction .nilReturn) 1 (getListNilValue auxiliary st)

/-- Closing a GetList returns NIL, preserving the original semantic heap,
cache, atomic fields, caller RAM and all non-result/non-stack registers.
The undefined XOR auxiliary flag remains an actual execution choice. -/
structure GetListNilReturnPost (semantic : AssemblyLisp.EvalState) (before out : State) : Prop where
  frame : BuiltinReturnFrame before out
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  result : out.regs .ax=encodePtr (.atom 0)

/-- The shared371 XOR AX,AX /373 RET has its full actual two-step contract.
NIL is computed by the real XOR; no return-word or output register is assumed. -/
theorem get_list_nil_return_execution {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=371)
    (world : BiosWorld) (auxiliary : Bool) :
    ArchitectureCore.Steps 2 st (getListNilReturn auxiliary st) ∧
      BiosExecution 2 st (getListNilReturn auxiliary st) world world [] ∧
      GetListNilReturnPost semantic st (getListNilReturn auxiliary st) := by
  have nextCode : RuntimeCodeLoaded (getListNilValue auxiliary st) := code
  have nextEntry : (getListNilValue auxiliary st).ip=373 := by
    change st.ip+2=373
    rw [entry]
    rfl
  have runtime : RuntimeCore.Steps 2 st (getListNilReturn auxiliary st) :=
    .succ ⟨auxiliary,get_list_site_step code .nilValue entry auxiliary⟩
      (.succ ⟨false,get_list_site_step nextCode .nilReturn nextEntry false⟩ (.zero _))
  have registers : ∀ reg, reg≠.ax → reg≠.sp → (getListNilReturn auxiliary st).regs reg=st.regs reg := by
    intro reg notAx notSp
    simp [getListNilReturn,getListNilValue,getListSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,wordXorData,setReg,setIp,setFlags,notAx,notSp]
  have frame : BuiltinReturnFrame st (getListNilReturn auxiliary st) :=
    ⟨rfl,rfl,rfl,rfl,registers,rfl,rfl,rfl⟩
  have result : (getListNilReturn auxiliary st).regs .ax=encodePtr (.atom 0) := by
    simp [getListNilReturn,getListNilValue,getListSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,wordXorData,setReg,setIp,setFlags,encodePtr]
  exact ⟨ArchitectureCore.base_steps_lift runtime,bios_execution_base_steps runtime world,
    ⟨frame,builtin_return_eval_memory rep frame,code,result⟩⟩

/-- Every observed two-step shared NIL return retains its original XOR AF
choice. The RET action ignores auxiliary choices rather than constraining them. -/
theorem get_list_nil_return_actual {st out : State} (code : RuntimeCodeLoaded st) (entry : st.ip=371)
    (actual : ArchitectureCore.Steps 2 st out) :
    ∃ auxiliary : Bool, out=getListNilReturn auxiliary st := by
  cases actual with
  | succ first rest =>
    obtain ⟨auxiliary,firstSame⟩ := get_list_site_actual code .nilValue entry first
    simp only [getListSiteLength] at firstSame
    cases firstSame
    have nextCode : RuntimeCodeLoaded (getListNilValue auxiliary st) := code
    have nextEntry : (getListNilValue auxiliary st).ip=373 := by
      change st.ip+2=373
      rw [entry]
      rfl
    cases rest with
    | succ second final =>
      obtain ⟨returnAux,secondSame⟩ := get_list_site_actual nextCode .nilReturn nextEntry second
      have fixed : RuntimeCore.execute returnAux (getListSiteInstruction .nilReturn) 1
          (getListNilValue auxiliary st)=getListNilReturn auxiliary st := rfl
      simp only [getListSiteLength] at secondSame
      rw [fixed] at secondSame
      cases final
      exact ⟨auxiliary,secondSame⟩

/-- ANY actual first-caller-return trace beginning at shared371 is forced
to consume exactly XOR/RET. The original stack boundary establishes both
step guards and then the actual RET establishes first stop. No two-step
budget, selected output state, NIL value or successful post is a premise. -/
theorem get_list_nil_caller_return {semantic : AssemblyLisp.EvalState}
    {count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic st) (code : RuntimeCodeLoaded st) (entry : st.ip=371)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=2 ∧ world=after ∧ events=[] ∧
      ∃ auxiliary : Bool, out=getListNilReturn auxiliary st ∧ GetListNilReturnPost semantic st out := by
  have active := intern_caller_same_stack_active stack
  obtain ⟨auxiliary,firstCount,firstCost,firstTail⟩ := get_list_until_cpu_head code .nilValue entry
    (intern_caller_run_nonempty active run) run
  have nextCode : RuntimeCodeLoaded (getListNilValue auxiliary st) := code
  have nextEntry : (getListNilValue auxiliary st).ip=373 := by
    change st.ip+2=373
    rw [entry]
    rfl
  have nextStack : (getListNilValue auxiliary st).regs .sp=original.regs .sp := stack
  have nextActive := intern_caller_same_stack_active nextStack
  obtain ⟨returnAux,remaining,returnCost,tail⟩ := get_list_until_cpu_head nextCode .nilReturn nextEntry
    (intern_caller_run_nonempty nextActive firstTail) firstTail
  have fixed : RuntimeCore.execute returnAux (getListSiteInstruction .nilReturn) 1
      (getListNilValue auxiliary st)=getListNilReturn auxiliary st := rfl
  simp only [getListSiteLength] at tail
  rw [fixed] at tail
  have stopped : internCallerBoundary original (getListNilReturn auxiliary st) := by
    change st.regs .sp+2=original.regs .sp+2
    rw [stack]
  obtain ⟨remainingZero,sameOut,sameAfter,empty⟩ := bios_until_at_stop tail stopped
  have full := get_list_nil_return_execution rep code entry world auxiliary
  refine ⟨by omega,sameAfter,empty,auxiliary,sameOut.symm,?_⟩
  rw [←sameOut]
  exact full.2.2

end SectorLisp.X86
#print axioms SectorLisp.X86.get_list_nil_return_execution
#print axioms SectorLisp.X86.get_list_nil_return_actual
#print axioms SectorLisp.X86.get_list_nil_caller_return
