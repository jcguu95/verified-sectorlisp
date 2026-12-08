import SectorLisp.X86.CdrBuiltinTail
import SectorLisp.X86.BinaryBuiltinBranch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem builtin_branch_runtime_code {st : State} (code : RuntimeCodeLoaded st)
    (site : BuiltinSite) :
    RuntimeCodeLoaded (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st) := by
  have frame := builtin_site_memory_frame site false st
  intro i bound
  simpa [frame.1,frame.2] using code i bound

private theorem builtin_branch_runtime_step {st : State} (code : RuntimeCodeLoaded st)
    (site : BuiltinSite) (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site)) :
    RuntimeCore.Step st (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st) :=
  ⟨false,builtin_site_step code site entry false⟩

private theorem builtin_branch_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

private theorem builtin_eight_comparisons_runtime {st : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260)
    (ip1 : (cdrBranch1 st).ip = 262) (ip2 : (cdrBranch2 st).ip = 264)
    (ip3 : (cdrBranch3 st).ip = 266) (ip4 : (cdrBranch4 st).ip = 268)
    (ip5 : (cdrBranch5 st).ip = 270) (ip6 : (cdrBranch6 st).ip = 272)
    (ip7 : (cdrBranch7 st).ip = 274) :
    RuntimeCore.Steps 8 st (cdrBranch8 st) := by
  have code1 : RuntimeCodeLoaded (cdrBranch1 st) := builtin_branch_runtime_code code .printCompare
  have code2 : RuntimeCodeLoaded (cdrBranch2 st) := builtin_branch_runtime_code code1 .printBranch
  have code3 : RuntimeCodeLoaded (cdrBranch3 st) := builtin_branch_runtime_code code2 .readCompare
  have code4 : RuntimeCodeLoaded (cdrBranch4 st) := builtin_branch_runtime_code code3 .readBranch
  have code5 : RuntimeCodeLoaded (cdrBranch5 st) := builtin_branch_runtime_code code4 .carCompare
  have code6 : RuntimeCodeLoaded (cdrBranch6 st) := builtin_branch_runtime_code code5 .carBranch
  have code7 : RuntimeCodeLoaded (cdrBranch7 st) := builtin_branch_runtime_code code6 .consCompare
  exact .succ (builtin_branch_runtime_step code .printCompare entry) (.succ (builtin_branch_runtime_step code1 .printBranch ip1) (.succ (builtin_branch_runtime_step code2 .readCompare ip2) (.succ (builtin_branch_runtime_step code3 .readBranch ip3) (.succ (builtin_branch_runtime_step code4 .carCompare ip4) (.succ (builtin_branch_runtime_step code5 .carBranch ip5) (.succ (builtin_branch_runtime_step code6 .consCompare ip6) (.succ (builtin_branch_runtime_step code7 .cdrBranch ip7) (.zero _))))))))

/-- Actual CDR comparisons retain the full semantic low-symbol interval. -/
theorem cdr_branch_runtime {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (low : symbol<42)
    (notPrint : symbol ≠ 28) (notRead : symbol ≠ 23) (notCar : symbol ≠ 34)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 8 st (cdrBranch8 st) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩ := cdr_branch_ips word low notPrint notRead notCar entry
  exact builtin_eight_comparisons_runtime code entry ip1 ip2 ip3 ip4 ip5 ip6 ip7

/-- Actual CONS/EQ comparisons cover tag42 and the complete EQ43..49 range,
with no restriction to a canonical EQ symbol. Their final JB is untaken. -/
theorem binary_builtin_runtime {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (lower : 42≤symbol) (upper : symbol<50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 8 st (cdrBranch8 st) := by
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩ := binary_builtin_ips word lower upper entry
  exact builtin_eight_comparisons_runtime code entry ip1 ip2 ip3 ip4 ip5 ip6 ip7

/-- Real overlapping SCASW384 followed by MOV385/RET387 is CPU-only for
any direction flag and arbitrary ES comparison bytes. Semantic CDR results
still require their existing DF=0 premise, rather than assuming ES=DS. -/
theorem cdr_actual_runtime {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip = 384) :
    RuntimeCore.Steps 3 st (cdrRun st) := by
  have firstCode : RuntimeCodeLoaded (cdr1 st) := code
  have firstIp : (cdr1 st).ip = 385 := by
    simp [cdr1,FullCore.execute,setIp,entry]
  have first : RuntimeCore.Step st (cdr1 st) := ⟨false,builtin_site_step code .cdrAdvance entry false⟩
  exact .succ first
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (car_steps firstCode firstIp).1))

/-- Full CDR tail: eight actual comparisons/branches plus SCASW/MOV/RET. -/
theorem cdr_builtin_tail_runtime {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol = .cdr)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    RuntimeCore.Steps 11 st (cdrBuiltinTailRun st) := by
  obtain ⟨low,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  have frame := cdr_branch_frame st
  have actualCode : RuntimeCodeLoaded (cdrBranch8 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using code i bound
  have actualIp := (cdr_branch_ips word low notPrint notRead notCar entry).2.2.2.2.2.2.2
  exact builtin_branch_runtime_append (cdr_branch_runtime word low notPrint notRead notCar code entry)
    (cdr_actual_runtime actualCode actualIp)

end SectorLisp.X86

#print axioms SectorLisp.X86.cdr_branch_runtime
#print axioms SectorLisp.X86.binary_builtin_runtime
#print axioms SectorLisp.X86.cdr_actual_runtime
#print axioms SectorLisp.X86.cdr_builtin_tail_runtime
