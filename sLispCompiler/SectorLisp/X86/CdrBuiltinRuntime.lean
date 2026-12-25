import SectorLisp.X86.BuiltinRuntime
import SectorLisp.X86.ApplyCdr

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem cdr_runtime_code {before : State} (code : RuntimeCodeLoaded before)
    (site : BuiltinSite) (auxiliary : Bool) :
    RuntimeCodeLoaded (RuntimeCore.execute auxiliary (builtinSiteInstruction site) (builtinSiteLength site) before) := by
  have frame := builtin_site_memory_frame site auxiliary before
  intro index inside
  simpa only [frame.1,frame.2] using code index inside

private theorem cdr_runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Eight actual CMP/branch instructions for every CDR interval tag.
The semantic kind derives every branch address from the original word.
All steps consume pinned binary bytes and have no firmware event. -/
theorem observed_cdr_branch_runtime {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260) :
    RuntimeCore.Steps 8 before (cdrBranch8 before) := by
  obtain ⟨low,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  obtain ⟨ip1,ip2,ip3,ip4,ip5,ip6,ip7,ip8⟩ := cdr_branch_ips word low notPrint notRead notCar entry
  have code1 : RuntimeCodeLoaded (cdrBranch1 before) := cdr_runtime_code code .printCompare false
  have code2 : RuntimeCodeLoaded (cdrBranch2 before) := cdr_runtime_code code1 .printBranch false
  have code3 : RuntimeCodeLoaded (cdrBranch3 before) := cdr_runtime_code code2 .readCompare false
  have code4 : RuntimeCodeLoaded (cdrBranch4 before) := cdr_runtime_code code3 .readBranch false
  have code5 : RuntimeCodeLoaded (cdrBranch5 before) := cdr_runtime_code code4 .carCompare false
  have code6 : RuntimeCodeLoaded (cdrBranch6 before) := cdr_runtime_code code5 .carBranch false
  have code7 : RuntimeCodeLoaded (cdrBranch7 before) := cdr_runtime_code code6 .consCompare false
  exact (.succ ⟨false,builtin_site_step code .printCompare entry false⟩ (.succ ⟨false,builtin_site_step code1 .printBranch ip1 false⟩ (.succ ⟨false,builtin_site_step code2 .readCompare ip2 false⟩ (.succ ⟨false,builtin_site_step code3 .readBranch ip3 false⟩ (.succ ⟨false,builtin_site_step code4 .carCompare ip4 false⟩ (.succ ⟨false,builtin_site_step code5 .carBranch ip5 false⟩ (.succ ⟨false,builtin_site_step code6 .consCompare ip6 false⟩ (.succ ⟨false,builtin_site_step code7 .cdrBranch ip7 false⟩ (.zero _)))))))))

/-- Actual overlapping SCASW384 advances DI before MOV385/RET387. The
complete three-instruction runtime trace supplies no CDR value or BIOS law. -/
theorem observed_cdr_suffix_runtime {before : State} (code : RuntimeCodeLoaded before) (entry : before.ip=384) :
    RuntimeCore.Steps 3 before (cdrRun before) := by
  have carCode : RuntimeCodeLoaded (cdr1 before) := code
  have carIp : (cdr1 before).ip=385 := by
    change before.ip+1=385
    rw [entry]
    rfl
  have first : RuntimeCore.Step before (cdr1 before) := ⟨false,builtin_site_step code .cdrAdvance entry false⟩
  exact .succ first (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift (car_steps carCode carIp).1))

/-- The finite actual eleven-step CDR tail joins its eight comparisons and
three SCASW/MOV/RET steps for all noncanonical interval symbols. -/
theorem observed_cdr_builtin_tail_runtime {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (code : RuntimeCodeLoaded before) (entry : before.ip=260) :
    RuntimeCore.Steps 11 before (cdrBuiltinTailRun before) := by
  have frame := cdr_branch_frame before
  have suffixCode : RuntimeCodeLoaded (cdrBranch8 before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  obtain ⟨low,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  have suffixIp := (cdr_branch_ips word low notPrint notRead notCar entry).2.2.2.2.2.2.2
  exact cdr_runtime_append (observed_cdr_branch_runtime word kind code entry)
    (observed_cdr_suffix_runtime suffixCode suffixIp)

/-- Any actual TEST AF can supply the finite seventeen-step Apply CDR
runtime witness. All later branches/reads follow the same original operator
word and pinned bytes. No reader/printer firmware or semantic output oracle. -/
theorem observed_apply_cdr_runtime {before : State} {symbol : Nat}
    (word : before.regs .ax=encodePtr (.atom symbol)) (kind : AssemblyLisp.builtinKind symbol=.cdr)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334) (auxiliary : Bool) :
    RuntimeCore.Steps 17 before (applyCdrRun auxiliary before) := by
  obtain ⟨tagBound,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  have low : symbol≤50 := by omega
  have notAtom : symbol≠50 := by omega
  have dispatchFrame := apply_dispatch_frame auxiliary before
  have headerFrame := builtin_header_frame (applyDispatch auxiliary before)
  have dispatchIp := apply_atom_dispatch_ip word (by omega) entry auxiliary
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have tailWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=encodePtr (.atom symbol) :=
    (headerFrame.registers .ax (by decide)).trans dispatchWord
  have tailIp : (builtinHeader4 (applyDispatch auxiliary before)).ip=260 := by
    simpa only [if_neg notAtom] using (builtin_header_ips dispatchWord low dispatchIp).2.2.2
  have tailCode : RuntimeCodeLoaded (builtinHeader4 (applyDispatch auxiliary before)) := by
    intro index inside
    simpa only [headerFrame.memory,headerFrame.segments,dispatchFrame.memory,dispatchFrame.segments]
      using code index inside
  exact cdr_runtime_append (apply_builtin_header_runtime word low code entry auxiliary)
    (observed_cdr_builtin_tail_runtime tailWord kind tailCode tailIp)

end SectorLisp.X86

#print axioms SectorLisp.X86.observed_cdr_branch_runtime
#print axioms SectorLisp.X86.observed_cdr_suffix_runtime
#print axioms SectorLisp.X86.observed_cdr_builtin_tail_runtime
#print axioms SectorLisp.X86.observed_apply_cdr_runtime
