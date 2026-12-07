import SectorLisp.X86.PrintBuiltinEntryBios
import SectorLisp.X86.ApplyBuiltinUntilEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem print_entry_branch_stack (before : State) (condition : Condition) (offset : Word) (length : Nat) :
    (execute (.branch condition offset) length before).regs .sp=before.regs .sp := by
  simp only [execute]
  split <;> rfl

private theorem print_entry_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) : RuntimeCodeLoaded out := by
  intro index inside
  simpa only [memory,segments] using code index inside

private theorem print_entry_branch_frame (before : State) (condition : Condition) (offset : Word) :
    PairlisControlFrame before (execute (.branch condition offset) 2 before) := by
  simp only [execute]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem print_entry_tail_frame (before : State) : PairlisControlFrame before (carBranch2 before) := by
  have first : PairlisControlFrame before (carBranch1 before) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact builtin_control_frame_trans first (print_entry_branch_frame (carBranch1 before) _ _)

/-- Raw AX28 forces the actual low-builtin CMP/JA/MOV/JE header path.
Each of the four real CPU inputs remains below the outer stack ceiling.
The original full header frame/code and the same remaining trace are kept. -/
theorem builtin_header_bounded_until_print {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=28) (code : RuntimeCodeLoaded before) (entry : before.ip=251)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (builtinHeader4 before) out world after events ∧
      RuntimeCodeLoaded (builtinHeader4 before) ∧ BuiltinHeaderFrame before (builtinHeader4 before) ∧
      (builtinHeader4 before).ip=260 := by
  have ips := builtin_header_ips (symbol := 28) word (by decide) entry
  obtain ⟨firstCount,firstCost,firstTail⟩ :=
    builtin_fixed_until_cpu_head code .limit entry (excluded _ bounded)
      (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt firstCount (builtinHeader1 before) out world after events at firstTail
  have firstFrame := builtin_site_memory_frame .limit false before
  have firstCode : RuntimeCodeLoaded (builtinHeader1 before) := print_entry_code code firstFrame.1 firstFrame.2
  have firstSp : (builtinHeader1 before).regs .sp=before.regs .sp := rfl
  obtain ⟨secondCount,secondCost,secondTail⟩ :=
    builtin_fixed_until_cpu_head firstCode .resolve ips.1
      (excluded _ (by simpa only [firstSp] using bounded)) (by decide) (by decide) (by decide) firstTail
  change BiosExecutionUntil halt secondCount (builtinHeader2 before) out world after events at secondTail
  have secondFrame := builtin_site_memory_frame .resolve false (builtinHeader1 before)
  have secondCode : RuntimeCodeLoaded (builtinHeader2 before) := print_entry_code firstCode secondFrame.1 secondFrame.2
  have secondSp : (builtinHeader2 before).regs .sp=(builtinHeader1 before).regs .sp :=
    print_entry_branch_stack (builtinHeader1 before) .above (signedByte 73) 2
  obtain ⟨thirdCount,thirdCost,thirdTail⟩ :=
    builtin_fixed_until_cpu_head secondCode .first ips.2.1
      (excluded _ (by simpa only [secondSp,firstSp] using bounded)) (by decide) (by decide) (by decide) secondTail
  change BiosExecutionUntil halt thirdCount (builtinHeader3 before) out world after events at thirdTail
  have thirdFrame := builtin_site_memory_frame .first false (builtinHeader2 before)
  have thirdCode : RuntimeCodeLoaded (builtinHeader3 before) := print_entry_code secondCode thirdFrame.1 thirdFrame.2
  have thirdSp : (builtinHeader3 before).regs .sp=(builtinHeader2 before).regs .sp := rfl
  obtain ⟨remaining,lastCost,tail⟩ :=
    builtin_fixed_until_cpu_head thirdCode .atomBranch ips.2.2.1
      (excluded _ (by simpa only [thirdSp,secondSp,firstSp] using bounded))
      (by decide) (by decide) (by decide) thirdTail
  change BiosExecutionUntil halt remaining (builtinHeader4 before) out world after events at tail
  have frame := builtin_header_frame before
  exact ⟨remaining,by omega,tail,print_entry_code code frame.memory frame.segments,frame,
    by simpa only [if_neg (show (28 : Nat) ≠ 50 from by decide)] using ips.2.2.2⟩

/-- Actual CMP AL28/JE at260/262 derives159 from raw AX28. Both real
inputs preserve SP, and every fixed action comes from the consumed opcode.
The complete original tail frame and same remaining run are retained. -/
theorem print_builtin_bounded_until_tail {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=28) (code : RuntimeCodeLoaded before) (entry : before.ip=260)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (carBranch2 before) out world after events ∧
      RuntimeCodeLoaded (carBranch2 before) ∧ PairlisControlFrame before (carBranch2 before) ∧
      (carBranch2 before).ip=159 := by
  obtain ⟨comparedCount,comparedCost,comparedTail⟩ :=
    builtin_fixed_until_cpu_head code .printCompare entry (excluded _ bounded)
      (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt comparedCount (carBranch1 before) out world after events at comparedTail
  have comparedSp : (carBranch1 before).regs .sp=before.regs .sp := rfl
  have comparedCode : RuntimeCodeLoaded (carBranch1 before) := code
  have comparedIp : (carBranch1 before).ip=262 := by
    unfold carBranch1
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,execute,setIp]
    rw [entry] <;> simp [byteAluData,setIp] <;> decide
  obtain ⟨remaining,branchCost,tail⟩ :=
    builtin_fixed_until_cpu_head comparedCode .printBranch comparedIp
      (excluded _ (by simpa only [comparedSp] using bounded)) (by decide) (by decide) (by decide) comparedTail
  change BiosExecutionUntil halt remaining (carBranch2 before) out world after events at tail
  have frame := print_entry_tail_frame before
  exact ⟨remaining,by omega,tail,print_entry_code code frame.memory frame.segments,frame,
    (print_builtin_tail_runtime word code entry).2⟩

/-- ONE observed Apply334 trace executes its two-step actual TEST/JNS,
four-step current-heap builtin header and two-step PRINT comparison. The
represented original arguments derive first DI and all original caller/heap
frames at159. No successful printer endpoint, AF or branch is supplied. -/
theorem apply_print_bounded_until_entry {halt : State → Prop} {ceiling count : Nat}
    {semantic : AssemblyLisp.EvalState} {arguments first rest : Ptr}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before) (cell : AssemblyLisp.fetch semantic arguments=some (first,rest))
    (operatorWord : before.regs .ax=28) (argumentsWord : before.regs .si=encodePtr arguments)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ auxiliary remaining, count=8+remaining ∧
      BiosExecutionUntil halt remaining (printBuiltinEntry auxiliary before) out world after events ∧
      PrintBuiltinEntryPost semantic before (printBuiltinEntry auxiliary before) first ∧
      ArchitectureCore.Steps 8 before (printBuiltinEntry auxiliary before) ∧
      BiosExecution 8 before (printBuiltinEntry auxiliary before) world world [] := by
  obtain ⟨auxiliary,headerCount,dispatchCost,headerTail,dispatchCode,dispatchFrame,target,dispatchCpu⟩ :=
    apply_bounded_until_dispatch code entry bounded excluded observed
  have dispatchIp := apply_atom_dispatch_ip (symbol := 28) operatorWord (by decide) entry auxiliary
  have dispatchWord : (applyDispatch auxiliary before).regs .ax=28 :=
    (congrFun dispatchFrame.registers .ax).trans operatorWord
  have dispatchBound : ((applyDispatch auxiliary before).regs .sp).toNat≤ceiling := by
    simpa only [congrFun dispatchFrame.registers .sp] using bounded
  obtain ⟨tailCount,headerCost,tailTrace,headerCode,headerFrame,headerIp⟩ :=
    builtin_header_bounded_until_print dispatchWord dispatchCode dispatchIp dispatchBound excluded headerTail
  have headerWord : (builtinHeader4 (applyDispatch auxiliary before)).regs .ax=28 :=
    (headerFrame.registers .ax (by decide)).trans dispatchWord
  have headerBound : ((builtinHeader4 (applyDispatch auxiliary before)).regs .sp).toNat≤ceiling := by
    simpa only [headerFrame.registers .sp (by decide)] using dispatchBound
  obtain ⟨remaining,tailCost,tail,tailCode,tailFrame,tailIp⟩ :=
    print_builtin_bounded_until_tail headerWord headerCode headerIp headerBound excluded tailTrace
  change BiosExecutionUntil halt remaining (printBuiltinEntry auxiliary before) out world after events at tail
  have entryTrace := apply_print_entry_bios rep cell operatorWord argumentsWord code entry auxiliary world
  exact ⟨auxiliary,remaining,by omega,tail,entryTrace.2,bios_execution_steps entryTrace.1,entryTrace.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_header_bounded_until_print
#print axioms SectorLisp.X86.print_builtin_bounded_until_tail
#print axioms SectorLisp.X86.apply_print_bounded_until_entry
