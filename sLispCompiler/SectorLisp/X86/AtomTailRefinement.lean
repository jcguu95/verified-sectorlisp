import SectorLisp.X86.AtomTailMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Bounded pointer encoding supplies actual SF. It covers every represented
atom, including NIL and noncanonical low-symbol offsets. -/
theorem atom_tail_pointer_sign {st : State} {next : Nat} {pointer : Ptr}
    (capacity : next < 8192) (bound : PtrInHeap next pointer)
    (word : st.regs .di = encodePtr pointer) (auxiliary : Bool) :
    (atomTail1 auxiliary st).flags.sign = (match pointer with | .atom _ => false | .cell _ => true) := by
  cases pointer with
  | atom symbol =>
    change (atomTail1 auxiliary st).flags.sign = false
    rw [atom_tail_sign,word]
    have small : symbol < 65536 := by change symbol<32768 at bound; omega
    simp only [encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    have below : ¬ 32768 ≤ symbol := by change symbol<32768 at bound; omega
    simp [below]
  | cell address =>
    change (atomTail1 auxiliary st).flags.sign = true
    rw [atom_tail_sign,word]
    have small : address < 8192 := by change address<next at bound; omega
    simp only [encodePtr,encodeCell_toNat small]
    have high : 32768 ≤ 32768+4*address := by omega
    simp [high]

/-- The true path writes AL only, so the real source AX=50 establishes AH=0.
The false path executes XOR AX,AX. Neither result depends on AF. -/
theorem atom_tail_result {st : State} {next : Nat} {pointer : Ptr}
    (capacity : next < 8192) (bound : PtrInHeap next pointer)
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = 50)
    (firstAuxiliary lastAuxiliary : Bool) :
    (atomTail4 firstAuxiliary lastAuxiliary st).regs .ax = encodePtr (AssemblyLisp.atomResult pointer) := by
  have flag := atom_tail_pointer_sign capacity bound pointerWord firstAuxiliary
  have branchRegisters (source : State) (condition : Condition) (offset : Word) (length : Nat) :
      (execute (.branch condition offset) length source).regs = source.regs := by
    simp only [execute]
    split <;> rfl
  have registers : (atomTail2 firstAuxiliary st).regs = st.regs := branchRegisters _ _ _ _
  cases pointer with
  | atom symbol =>
    change (atomTail1 firstAuxiliary st).flags.sign = false at flag
    simp [atomTail4,atomTail3,flag,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,AssemblyLisp.atomResult,AssemblyLisp.truth,encodePtr,byteMoveData,
      RuntimeCore.readByteSource,writeByteLocation,writeByteReg,byteRegWord,byteRegHigh,setReg,setFlags,setIp,registers,operatorWord] <;> decide
  | cell address =>
    change (atomTail1 firstAuxiliary st).flags.sign = true at flag
    simp [atomTail4,atomTail3,flag,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,AssemblyLisp.atomResult,encodePtr,wordXorData,setReg,setFlags,setIp,registers]

/-- ATOM's complete actual tail yields the common Apply post. Its real caller
return and heap/byte frame are derived from the four decoded instructions. -/
theorem atom_tail_execution {semantic : AssemblyLisp.EvalState} {st : State} {pointer : Ptr}
    (rep : EvalMemoryRep semantic st) (bound : PtrInHeap semantic.data.next pointer)
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = 50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 367) (firstAuxiliary lastAuxiliary : Bool) :
    ArchitectureCore.Steps 4 st (atomTail4 firstAuxiliary lastAuxiliary st) ∧
    ApplyProcedurePost semantic semantic st (atomTail4 firstAuxiliary lastAuxiliary st) (AssemblyLisp.atomResult pointer) := by
  have resultBound : PtrInHeap semantic.data.next (AssemblyLisp.atomResult pointer) := by
    cases pointer with
    | atom symbol => change 4<32768; decide
    | cell address => change 0<32768; decide
  exact ⟨atom_tail_steps code entry firstAuxiliary lastAuxiliary,
    builtin_return_apply_post rep code (atom_tail_frame firstAuxiliary lastAuxiliary st)
      (atom_tail_result rep.heap.capacity bound pointerWord operatorWord firstAuxiliary lastAuxiliary) resultBound⟩

/-- All observed tails, including independently chosen TEST/XOR AF values,
meet the represented semantic result and real procedure post. -/
theorem atom_tail_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {pointer : Ptr}
    (rep : EvalMemoryRep semantic st) (bound : PtrInHeap semantic.data.next pointer)
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = 50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 367) (actual : ArchitectureCore.Steps 4 st out) :
    ApplyProcedurePost semantic semantic st out (AssemblyLisp.atomResult pointer) := by
  obtain ⟨firstAuxiliary,lastAuxiliary,same⟩ := atom_tail_actual code entry actual
  rw [same]
  exact (atom_tail_execution rep bound pointerWord operatorWord code entry firstAuxiliary lastAuxiliary).2

end SectorLisp.X86

#print axioms SectorLisp.X86.atom_tail_pointer_sign
#print axioms SectorLisp.X86.atom_tail_result
#print axioms SectorLisp.X86.atom_tail_execution
#print axioms SectorLisp.X86.atom_tail_actual_post
