import SectorLisp.X86.BuiltinHeader
import SectorLisp.X86.BuiltinApplyFrame
import SectorLisp.X86.CarBuiltinTail
import SectorLisp.X86.AtomTailMachine
import SectorLisp.X86.ApplyNamedBios

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem builtin_runtime_code {st : State} (code : RuntimeCodeLoaded st)
    (site : BuiltinSite) (auxiliary : Bool) :
    RuntimeCodeLoaded (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st) := by
  have frame := builtin_site_memory_frame site auxiliary st
  intro i bound
  simpa [frame.1,frame.2] using code i bound

private theorem builtin_runtime_step {st : State} (code : RuntimeCodeLoaded st)
    (site : BuiltinSite) (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.Step st (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) st) :=
  ⟨auxiliary,builtin_site_step code site entry auxiliary⟩

private theorem builtin_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- The real four-instruction builtin header is CPU-only. Its CMP/JA/JE
addresses are derived from the actual bounded operator word. -/
theorem builtin_header_runtime {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol ≤ 50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    RuntimeCore.Steps 4 st (builtinHeader4 st) := by
  have ips := builtin_header_ips word bounded entry
  have code1 : RuntimeCodeLoaded (builtinHeader1 st) := builtin_runtime_code code .limit false
  have code2 : RuntimeCodeLoaded (builtinHeader2 st) := builtin_runtime_code code1 .resolve false
  have code3 : RuntimeCodeLoaded (builtinHeader3 st) := builtin_runtime_code code2 .first false
  exact .succ (builtin_runtime_step code .limit entry false)
    (.succ (builtin_runtime_step code1 .resolve ips.1 false)
      (.succ (builtin_runtime_step code2 .first ips.2.1 false)
        (.succ (builtin_runtime_step code3 .atomBranch ips.2.2.1 false) (.zero _))))

/-- Actual Apply334 TEST/JNS and low builtin header reach the real tail
entry in six CPU instructions. This supports every bounded low builtin,
including READ/PRINT entry composition; it assumes no builtin result. -/
theorem apply_builtin_header_runtime {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol ≤ 50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (auxiliary : Bool) :
    RuntimeCore.Steps 6 st (builtinHeader4 (applyDispatch auxiliary st)) := by
  have frame := apply_dispatch_frame auxiliary st
  have dispatchCode : RuntimeCodeLoaded (applyDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using code i bound
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry auxiliary
  exact builtin_runtime_append (apply_dispatch_runtime code entry auxiliary)
    (builtin_header_runtime ((congrFun frame.registers .ax).trans word) bounded dispatchCode dispatchIp)

/-- Three actual comparison/branch pairs select CAR without firmware. -/
theorem car_branch_runtime {st : State} (word : st.regs .ax = 34)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 6 st (carBranch6 st) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6⟩ := car_branch_ips word entry
  have code1 : RuntimeCodeLoaded (carBranch1 st) := builtin_runtime_code code .printCompare false
  have code2 : RuntimeCodeLoaded (carBranch2 st) := builtin_runtime_code code1 .printBranch false
  have code3 : RuntimeCodeLoaded (carBranch3 st) := builtin_runtime_code code2 .readCompare false
  have code4 : RuntimeCodeLoaded (carBranch4 st) := builtin_runtime_code code3 .readBranch false
  have code5 : RuntimeCodeLoaded (carBranch5 st) := builtin_runtime_code code4 .carCompare false
  exact .succ (builtin_runtime_step code .printCompare entry false)
    (.succ (builtin_runtime_step code1 .printBranch ip1 false)
      (.succ (builtin_runtime_step code2 .readCompare ip2 false)
        (.succ (builtin_runtime_step code3 .readBranch ip3 false)
          (.succ (builtin_runtime_step code4 .carCompare ip4 false)
            (.succ (builtin_runtime_step code5 .carBranch ip5 false) (.zero _))))))

/-- The complete CAR tail appends its actual MOV385/RET387 FullCore trace. -/
theorem car_builtin_tail_runtime {st : State} (word : st.regs .ax = 34)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 8 st (carBuiltinTailRun st) := by
  have frame := car_branch_frame st
  have carCode : RuntimeCodeLoaded (carBranch6 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using code i bound
  have carIp := (car_branch_ips word entry).2.2.2.2.2
  exact builtin_runtime_append (car_branch_runtime word code entry)
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (car_steps carCode carIp).1))

private theorem builtin_runtime_atom_ips {st : State} (firstAuxiliary lastAuxiliary : Bool) (entry : st.ip = 367) :
    (atomTail1 firstAuxiliary st).ip = 369 ∧
    (atomTail2 firstAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 371 else 285) ∧
    (atomTail3 firstAuxiliary lastAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 373 else 287) := by
  have first : (atomTail1 firstAuxiliary st).ip = 369 := by
    simp [atomTail1,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp,entry]
  have second : (atomTail2 firstAuxiliary st).ip = (if (atomTail1 firstAuxiliary st).flags.sign then 371 else 285) := by
    unfold atomTail2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds]
    rw [first]
    by_cases flag : (atomTail1 firstAuxiliary st).flags.sign = true <;> simp [flag,setIp] <;> decide
  refine ⟨first,second,?_⟩
  unfold atomTail3
  cases flag : (atomTail1 firstAuxiliary st).flags.sign <;>
    simp only [Bool.false_eq_true,if_false,if_true,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,setIp]
  all_goals (simp [second,flag,setIp,wordXorData,byteMoveData])

/-- Both actual ATOM tails are CPU-only. TEST and XOR retain independent
auxiliary flag choices; the real DI sign selects the branch. -/
theorem atom_tail_runtime {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 367)
    (firstAuxiliary lastAuxiliary : Bool) : RuntimeCore.Steps 4 st (atomTail4 firstAuxiliary lastAuxiliary st) := by
  have firstCode : RuntimeCodeLoaded (atomTail1 firstAuxiliary st) := loaded
  have branchFrame := builtin_site_memory_frame .truthBranch false (atomTail1 firstAuxiliary st)
  simp only [builtinSiteLength] at branchFrame
  have secondCode : RuntimeCodeLoaded (atomTail2 firstAuxiliary st) := by
    intro i bound
    simpa only [atomTail2,branchFrame.1,branchFrame.2] using firstCode i bound
  have ips := builtin_runtime_atom_ips firstAuxiliary lastAuxiliary entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ∀ auxiliary,
      RuntimeCore.Step before (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before code site ip auxiliary
    exact ⟨auxiliary,builtin_site_step code site ip auxiliary⟩
  cases flag : (atomTail1 firstAuxiliary st).flags.sign with
  | false =>
    have secondIp : (atomTail2 firstAuxiliary st).ip = 285 := by simpa [flag] using ips.2.1
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 287 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .truth lastAuxiliary (atomTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : RuntimeCore.Step (atomTail2 firstAuxiliary st) (atomTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .truth secondIp lastAuxiliary
    have fourthStep : RuntimeCore.Step (atomTail3 firstAuxiliary lastAuxiliary st) (atomTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .truthReturn thirdIp false
    exact .succ (lift loaded .atomTest entry firstAuxiliary)
      (.succ (lift firstCode .truthBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))
  | true =>
    have secondIp : (atomTail2 firstAuxiliary st).ip = 371 := by simpa [flag] using ips.2.1
    have thirdIp : (atomTail3 firstAuxiliary lastAuxiliary st).ip = 373 := by simpa [flag] using ips.2.2
    have thirdFrame := builtin_site_memory_frame .falseValue lastAuxiliary (atomTail2 firstAuxiliary st)
    simp only [builtinSiteLength] at thirdFrame
    have thirdCode : RuntimeCodeLoaded (atomTail3 firstAuxiliary lastAuxiliary st) := by
      intro i bound
      simpa [atomTail3,flag,thirdFrame.1,thirdFrame.2] using secondCode i bound
    have thirdStep : RuntimeCore.Step (atomTail2 firstAuxiliary st) (atomTail3 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail3,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift secondCode .falseValue secondIp lastAuxiliary
    have fourthStep : RuntimeCore.Step (atomTail3 firstAuxiliary lastAuxiliary st) (atomTail4 firstAuxiliary lastAuxiliary st) := by
      simpa only [atomTail4,flag,Bool.false_eq_true,if_false,if_true,builtinSiteLength] using lift thirdCode .falseReturn thirdIp false
    exact .succ (lift loaded .atomTest entry firstAuxiliary)
      (.succ (lift firstCode .truthBranch ips.1 false) (.succ thirdStep (.succ fourthStep (.zero _))))


end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_header_runtime
#print axioms SectorLisp.X86.apply_builtin_header_runtime
#print axioms SectorLisp.X86.car_branch_runtime
#print axioms SectorLisp.X86.car_builtin_tail_runtime
#print axioms SectorLisp.X86.atom_tail_runtime
