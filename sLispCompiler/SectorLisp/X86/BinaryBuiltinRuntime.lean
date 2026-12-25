import SectorLisp.X86.BinaryBuiltinEntry
import SectorLisp.X86.BuiltinBranchRuntime
import SectorLisp.X86.EqTailMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem binary_builtin_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- The actual MOV276/LODSW278/JE279 argument prefix is CPU-only. Its final
branch retains the incoming CMP zero flag; both argument reads are actual
memory reads, rather than primitive output instructions. -/
theorem binary_arguments_runtime {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip = 276) :
    RuntimeCore.Steps 3 st (binaryArgs3 st) := by
  have code1 : RuntimeCodeLoaded (binaryArgs1 st) := code
  have code2 : RuntimeCodeLoaded (binaryArgs2 st) := code
  have ip1 : (binaryArgs1 st).ip = 278 := by
    simp [binaryArgs1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,writeOperand,setReg,setIp,entry]
  have ip2 : (binaryArgs2 st).ip = 279 := by
    simp only [binaryArgs2,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,setIp]
    rw [ip1] <;> decide
  exact .succ ⟨false,builtin_site_step code .tail entry false⟩
    (.succ ⟨false,builtin_site_step code1 .second ip1 false⟩
      (.succ ⟨false,builtin_site_step code2 .consBranch ip2 false⟩ (.zero _)))

/-- Eleven real comparison and argument instructions reach the exact binary
CONS/EQ entry state. Tags42..49 are retained; no callee result is assumed. -/
theorem binary_builtin_entry_runtime {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 11 st (binaryBuiltinEntryRun st) := by
  have frame := binary_builtin_frame st
  have argumentCode : RuntimeCodeLoaded (cdrBranch8 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using code i bound
  have argumentIp := (binary_builtin_ips word lower upper entry).2.2.2.2.2.2.2
  exact binary_builtin_runtime_append (binary_builtin_runtime word lower upper code entry)
    (binary_arguments_runtime argumentCode argumentIp)

private theorem binary_runtime_eq_ips {st : State} (firstAuxiliary lastAuxiliary : Bool) (entry : st.ip = 281) :
    (eqTail1 firstAuxiliary st).ip = 283 ∧
    (eqTail2 firstAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 371 else 285) ∧
    (eqTail3 firstAuxiliary lastAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 373 else 287) := by
  have first : (eqTail1 firstAuxiliary st).ip = 283 := by
    simp [eqTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (eqTail2 firstAuxiliary st).ip = (if (!(eqTail1 firstAuxiliary st).flags.zero) then 371 else 285) := by
    unfold eqTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
    rw [first]
    by_cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold eqTail3
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (simp [second,flag,setIp,wordXorData,byteMoveData])

/-- Four actual EQ instructions cover both zero/nonzero XOR outcomes,
with independent auxiliary flags and the actual caller RET. -/
theorem eq_tail_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 281)
    (firstAuxiliary lastAuxiliary : Bool) : RuntimeCore.Steps 4 st (eqTail4 firstAuxiliary lastAuxiliary st) := by
  have firstCode : RuntimeCodeLoaded (eqTail1 firstAuxiliary st) := loaded
  have branchFrame := builtin_site_memory_frame .falseBranch false (eqTail1 firstAuxiliary st)
  simp only [builtinSiteLength] at branchFrame
  have secondCode : RuntimeCodeLoaded (eqTail2 firstAuxiliary st) := by
    intro i bound
    simpa only [eqTail2,branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := binary_runtime_eq_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      RuntimeCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (!(eqTail1 firstAuxiliary st).flags.zero) with
  | false =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (eqTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : RuntimeCore.Step (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .truth secondIp lastAuxiliary
    have fourthStep : RuntimeCore.Step (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .truthReturn thirdIp false
    exact .succ (lift loaded .equalTest entry firstAuxiliary)
      (.succ (lift firstCode .falseBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))
  | true =>
    have secondIp : (eqTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
    have thirdIp : (eqTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (eqTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (eqTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [eqTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : RuntimeCore.Step (eqTail2 firstAuxiliary st) (eqTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .falseValue secondIp lastAuxiliary
    have fourthStep : RuntimeCore.Step (eqTail3 firstAuxiliary lastAuxiliary st) (eqTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [eqTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .falseReturn thirdIp false
    exact .succ (lift loaded .equalTest entry firstAuxiliary)
      (.succ (lift firstCode .falseBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))


end SectorLisp.X86

#print axioms SectorLisp.X86.binary_arguments_runtime
#print axioms SectorLisp.X86.binary_builtin_entry_runtime
#print axioms SectorLisp.X86.eq_tail_runtime
