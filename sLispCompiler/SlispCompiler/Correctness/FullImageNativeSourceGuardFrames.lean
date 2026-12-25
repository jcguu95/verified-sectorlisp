import SlispCompiler.Correctness.FullImageNativeSourceHeaderTotalCpuBios
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- State before either real MOV/POP tail, including both guard outcomes. -/
def nativeSourceGuardFinal (head tail : Ptr) (site reject : Nat) (st : State) : State :=
  if (nativeSourceHeader4 head st).flags.zero then
    nativeSourceCdr4 tail site reject (nativeSourceHeaderSecondStart head site st)
  else setIp (nativeSourceHeader5 head st) (BitVec.ofNat 16 reject)
def nativeSourceGuardPassed (head tail : Ptr) (site : Nat) (st : State) : Bool :=
  (nativeSourceHeader4 head st).flags.zero && nativeSourceHeaderSecondZero head tail site st
/-- Arithmetic and both branches preserve all common registers after PUSH SI. -/
theorem nativeSourceHeader5_readonly (head : Ptr) (st : State) :
    (nativeSourceHeader5 head st).flags.direction=(nativeSourceCellAfterPush st).flags.direction ∧
    (∀ reg,reg≠.ax → reg≠.si → (nativeSourceHeader5 head st).regs reg=(nativeSourceCellAfterPush st).regs reg) := by
  have flags : (nativeSourceHeader5 head st).flags=(nativeSourceHeader4 head st).flags := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  have regs : (nativeSourceHeader5 head st).regs=(nativeSourceHeader4 head st).regs := by
    cases z : (nativeSourceHeader4 head st).flags.zero <;> simp [nativeSourceHeader5,nativeSourceCellRejectBranchInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,setIp,z]
  constructor
  · rw [flags];rfl
  · intro reg ax si
    rw [regs]
    simp [nativeSourceHeader4,nativeSourceHeader3,nativeSourceHeader2,nativeSourceCellCmpInstruction,nativeSourceCellLoadInstruction,nativeSourceCellMovInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setFlags,setIp,ax,si]
/-- The whole guard changes memory only at the actual saved-SI word. -/
theorem nativeSourceGuardFinal_frame (head tail : Ptr) (site reject : Nat) (st : State) :
    (nativeSourceGuardFinal head tail site reject st).memory=(nativeSourceCellAfterPush st).memory ∧
    (nativeSourceGuardFinal head tail site reject st).segments=st.segments ∧
    (nativeSourceGuardFinal head tail site reject st).flags.direction=st.flags.direction ∧
    (∀ reg,reg≠.ax → reg≠.si → (nativeSourceGuardFinal head tail site reject st).regs reg=(nativeSourceCellAfterPush st).regs reg) := by
  have first := nativeSourceHeader5_memory_segments head st
  have readonly := nativeSourceHeader5_readonly head st
  have second := nativeSourceCdr4_frame tail site reject (nativeSourceHeaderSecondStart head site st)
  have direction : (nativeSourceHeader5 head st).flags.direction=st.flags.direction := readonly.1
  cases z : (nativeSourceHeader4 head st).flags.zero
  · simpa [nativeSourceGuardFinal,z,setIp] using And.intro first.1 (And.intro first.2.1 (And.intro direction readonly.2))
  · refine ⟨?_,?_,?_,?_⟩
    · simpa [nativeSourceGuardFinal,z,nativeSourceHeaderSecondStart,setIp] using second.1.trans first.1
    · simpa [nativeSourceGuardFinal,z,nativeSourceHeaderSecondStart,setIp] using second.2.1.trans first.2.1
    · simpa [nativeSourceGuardFinal,z,nativeSourceHeaderSecondStart,setIp] using second.2.2.1.trans direction
    · intro reg ax si
      simpa [nativeSourceGuardFinal,z,nativeSourceHeaderSecondStart,setIp] using (second.2.2.2 reg ax).trans (readonly.2 reg ax si)
/-- The pending real POP reads exactly the original SI, on either rejection. -/
theorem nativeSourceGuardFinal_saved (head tail : Ptr) (site reject : Nat) (st : State) :
    (nativeSourceGuardFinal head tail site reject st).regs .sp=st.regs .sp-2 ∧
    loadWord (nativeSourceGuardFinal head tail site reject st) .ss ((nativeSourceGuardFinal head tail site reject st).regs .sp)=st.regs .si := by
  have frame := nativeSourceGuardFinal_frame head tail site reject st
  have sp : (nativeSourceGuardFinal head tail site reject st).regs .sp=(nativeSourceCellAfterPush st).regs .sp := frame.2.2.2 .sp (by decide) (by decide)
  refine ⟨sp,?_⟩
  change read16 (nativeSourceGuardFinal head tail site reject st).memory (physical ((nativeSourceGuardFinal head tail site reject st).segments .ss) ((nativeSourceGuardFinal head tail site reject st).regs .sp))=st.regs .si
  rw [frame.1,congrFun frame.2.1 .ss,sp]
  exact stack_store_here (st:=st) (offset:=st.regs .sp-2) (st.regs .si)
end SlispCompiler.Correctness
