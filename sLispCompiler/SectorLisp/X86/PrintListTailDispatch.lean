import SectorLisp.X86.PrintListSites
import SectorLisp.X86.PrintCharacterBios

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printListTailSpace (before : State) : State :=
  RuntimeCore.execute false (printListSiteInstruction .space) 2 before

def printListTailRestore (before : State) : State :=
  execute (.pop .si) 1 (printListTailSpace before)

def printListTailTest (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (printListSiteInstruction .testTail) 2 (printListTailRestore before)

def printListTailSign (auxiliary : Bool) (before : State) : State :=
  execute (.branch .sign (signedByte 242)) 2 (printListTailTest auxiliary before)

def printListTailEmpty (auxiliary : Bool) (before : State) : State :=
  execute (.branch .equal (BitVec.ofNat 16 5)) 2 (printListTailSign auxiliary before)

private structure ListTailBranchFrame (before out : State) : Prop where
  registers : out.regs=before.regs
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  flags : out.flags=before.flags

private theorem list_tail_branch_frame (before : State) (condition : Condition) (displacement : Word) :
    ListTailBranchFrame before (execute (.branch condition displacement) 2 before) := by
  change ListTailBranchFrame before
    (if conditionHolds before.flags condition=true then
      setIp (setIp before (before.ip+2)) (before.ip+2+displacement)
    else setIp before (before.ip+2))
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem list_tail_restored_source (before : State) :
    (printListTailRestore before).regs .si=loadWord before .ss (before.regs .sp) := rfl

private theorem list_tail_space_ip {before : State} (entry : before.ip=131) :
    (printListTailSpace before).ip=133 := by
  change before.ip+2=133
  rw [entry]
  rfl

private theorem list_tail_restore_ip {before : State} (entry : before.ip=131) :
    (printListTailRestore before).ip=134 := by
  change (printListTailSpace before).ip+1=134
  rw [list_tail_space_ip entry]
  rfl

private theorem list_tail_test_ip {before : State} (auxiliary : Bool) (entry : before.ip=131) :
    (printListTailTest auxiliary before).ip=136 := by
  change (printListTailRestore before).ip+2=136
  rw [list_tail_restore_ip entry]
  rfl

/-- Defined SF comes from the actual stack word restored into SI. -/
theorem print_list_tail_test_sign (auxiliary : Bool) (before : State) :
    (printListTailTest auxiliary before).flags.sign=
      decide (32768≤(loadWord before .ss (before.regs .sp)).toNat) := by
  change decide (32768≤((printListTailRestore before).regs .si &&&
    (printListTailRestore before).regs .si).toNat)= _
  rw [list_tail_restored_source]
  have same : loadWord before .ss (before.regs .sp) &&& loadWord before .ss (before.regs .sp)=
      loadWord before .ss (before.regs .sp) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]

/-- Defined ZF tests the restored word, independently of logical AF. -/
theorem print_list_tail_test_zero (auxiliary : Bool) (before : State) :
    (printListTailTest auxiliary before).flags.zero=true ↔ loadWord before .ss (before.regs .sp)=0 := by
  change ((((printListTailRestore before).regs .si &&& (printListTailRestore before).regs .si) == 0)=true) ↔ _
  rw [list_tail_restored_source]
  have same : loadWord before .ss (before.regs .sp) &&& loadWord before .ss (before.regs .sp)=
      loadWord before .ss (before.regs .sp) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]
  exact beq_iff_eq

/-- The true negative-tail branch re-enters124; all other words reach JE138. -/
theorem print_list_tail_sign_ip {before : State} (auxiliary : Bool) (entry : before.ip=131) :
    (printListTailSign auxiliary before).ip=
      if 32768≤(loadWord before .ss (before.regs .sp)).toNat then 124 else 138 := by
  by_cases high : 32768≤(loadWord before .ss (before.regs .sp)).toNat
  · have sign : (printListTailTest auxiliary before).flags.sign=true := by
      rw [print_list_tail_test_sign]
      simp [high]
    unfold printListTailSign
    simp only [execute,conditionHolds,sign,if_true,setIp,if_pos high]
    rw [list_tail_test_ip auxiliary entry]
    rfl
  · have sign : (printListTailTest auxiliary before).flags.sign=false := by
      rw [print_list_tail_test_sign]
      simp [high]
    unfold printListTailSign
    simp only [execute,conditionHolds,sign,Bool.false_eq_true,if_false,setIp,if_neg high]
    rw [list_tail_test_ip auxiliary entry]
    rfl

structure PrintListTailPost (before out : State) : Prop where
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  source : out.regs .si=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  accumulator : out.regs .ax=replaceLow (before.regs .ax) (BitVec.ofNat 8 32)
  character : readByteReg out .al=BitVec.ofNat 8 32
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

private theorem list_tail_sign_post (auxiliary : Bool) (before : State) :
    PrintListTailPost before (printListTailSign auxiliary before) := by
  have frame : ListTailBranchFrame (printListTailTest auxiliary before) (printListTailSign auxiliary before) :=
    list_tail_branch_frame (printListTailTest auxiliary before) .sign (signedByte 242)
  have source : (printListTailSign auxiliary before).regs .si=loadWord before .ss (before.regs .sp) :=
    (congrFun frame.registers .si).trans (list_tail_restored_source before)
  have stack : (printListTailSign auxiliary before).regs .sp=before.regs .sp+2 := by
    rw [frame.registers]
    rfl
  have ax : (printListTailSign auxiliary before).regs .ax=replaceLow (before.regs .ax) (BitVec.ofNat 8 32) := by
    rw [frame.registers]
    change (writeByteReg before .al (BitVec.ofNat 8 32)).regs .ax= _
    exact print_replace_low _ _
  have character : readByteReg (printListTailSign auxiliary before) .al=BitVec.ofNat 8 32 := by
    unfold readByteReg
    rw [frame.registers]
    change readByteReg (writeByteReg before .al (BitVec.ofNat 8 32)) .al= _
    exact readByteReg_write_same _ _ _
  have registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .sp →
      (printListTailSign auxiliary before).regs reg=before.regs reg := by
    intro reg notAx notSi notSp
    rw [frame.registers]
    simp [printListTailTest,printListTailRestore,printListTailSpace,printListSiteInstruction,
      RuntimeCore.execute,LogicCore.execute,execute,byteMoveData,writeByteLocation,
      writeByteReg,byteRegWord,byteRegHigh,setReg,setIp,wordTestData,setFlags,notAx,notSi,notSp]
  have direction : (printListTailSign auxiliary before).flags.direction=before.flags.direction :=
    congrArg (fun f => f.direction) frame.flags
  have interrupt : (printListTailSign auxiliary before).flags.interrupt=before.flags.interrupt :=
    congrArg (fun f => f.interrupt) frame.flags
  have trap : (printListTailSign auxiliary before).flags.trap=before.flags.trap :=
    congrArg (fun f => f.trap) frame.flags
  exact ⟨frame.memory,frame.segments,source,stack,ax,character,registers,direction,interrupt,trap⟩

/-- MOV AL32 / POP SI / TEST SI / JS are four actual event-free steps.
This prefixRun alone already completes the cons-tail branch. -/
theorem print_list_tail_sign_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=131) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 4 before (printListTailSign auxiliary before) ∧
    BiosExecution 4 before (printListTailSign auxiliary before) world world [] ∧
    RuntimeCodeLoaded (printListTailSign auxiliary before) ∧
    PrintListTailPost before (printListTailSign auxiliary before) := by
  have spaceCode : RuntimeCodeLoaded (printListTailSpace before) := code
  have restoreCode : RuntimeCodeLoaded (printListTailRestore before) := code
  have testCode : RuntimeCodeLoaded (printListTailTest auxiliary before) := code
  have first : RuntimeCore.Step before (printListTailSpace before) :=
    ⟨false,print_list_site_step code .space entry false⟩
  have second : RuntimeCore.Step (printListTailSpace before) (printListTailRestore before) :=
    ⟨false,print_list_site_step spaceCode .restoreTail (list_tail_space_ip entry) false⟩
  have third : RuntimeCore.Step (printListTailRestore before) (printListTailTest auxiliary before) :=
    ⟨auxiliary,print_list_site_step restoreCode .testTail (list_tail_restore_ip entry) auxiliary⟩
  have fourth : RuntimeCore.Step (printListTailTest auxiliary before) (printListTailSign auxiliary before) :=
    ⟨false,print_list_site_step testCode .nextCons (list_tail_test_ip auxiliary entry) false⟩
  have cpu : RuntimeCore.Steps 4 before (printListTailSign auxiliary before) :=
    .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  have post := list_tail_sign_post auxiliary before
  have outCode : RuntimeCodeLoaded (printListTailSign auxiliary before) := by
    intro i bound
    simpa only [post.memory,post.segments] using code i bound
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,outCode,post⟩

/-- For a nonnegative restored word, the actual JE138 either closes at145
for NIL or reaches dotted-tail marker140 for a nonzero atom. -/
theorem print_list_tail_empty_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=131) (auxiliary : Bool) (world : BiosWorld)
    (atomBound : (loadWord before .ss (before.regs .sp)).toNat<32768) :
    ArchitectureCore.Steps 5 before (printListTailEmpty auxiliary before) ∧
    BiosExecution 5 before (printListTailEmpty auxiliary before) world world [] ∧
    RuntimeCodeLoaded (printListTailEmpty auxiliary before) ∧
    PrintListTailPost before (printListTailEmpty auxiliary before) ∧
    (printListTailEmpty auxiliary before).ip=
      if loadWord before .ss (before.regs .sp)=0 then 145 else 140 := by
  have prefixRun := print_list_tail_sign_execution code entry auxiliary world
  have frame : ListTailBranchFrame (printListTailSign auxiliary before) (printListTailEmpty auxiliary before) :=
    list_tail_branch_frame (printListTailSign auxiliary before) .equal (BitVec.ofNat 16 5)
  have signIp : (printListTailSign auxiliary before).ip=138 := by
    simpa only [if_neg (show ¬32768≤(loadWord before .ss (before.regs .sp)).toNat from by omega)] using
      print_list_tail_sign_ip auxiliary entry
  have last : BiosExecution 1 (printListTailSign auxiliary before) (printListTailEmpty auxiliary before) world world [] :=
    (print_list_site_execution prefixRun.2.2.1 .empty signIp false world).2
  have run : BiosExecution 5 before (printListTailEmpty auxiliary before) world world [] := by
    simpa only [List.nil_append] using bios_execution_append prefixRun.2.1 last
  have old := prefixRun.2.2.2
  have post : PrintListTailPost before (printListTailEmpty auxiliary before) :=
    ⟨frame.memory.trans old.memory,frame.segments.trans old.segments,
      (congrFun frame.registers .si).trans old.source,(congrFun frame.registers .sp).trans old.stack,
      (congrFun frame.registers .ax).trans old.accumulator,
      by unfold readByteReg; rw [frame.registers]; exact old.character,
      (fun reg notAx notSi notSp => (congrFun frame.registers reg).trans (old.registers reg notAx notSi notSp)),
      (congrArg (fun f => f.direction) frame.flags).trans old.direction,
      (congrArg (fun f => f.interrupt) frame.flags).trans old.interrupt,
      (congrArg (fun f => f.trap) frame.flags).trans old.trap⟩
  have signFrame : ListTailBranchFrame (printListTailTest auxiliary before) (printListTailSign auxiliary before) :=
    list_tail_branch_frame (printListTailTest auxiliary before) .sign (signedByte 242)
  have zeroIff : (printListTailSign auxiliary before).flags.zero=true ↔
      loadWord before .ss (before.regs .sp)=0 := by
    rw [signFrame.flags]
    exact print_list_tail_test_zero auxiliary before
  have target : (printListTailEmpty auxiliary before).ip=
      if loadWord before .ss (before.regs .sp)=0 then 145 else 140 := by
    by_cases nil : loadWord before .ss (before.regs .sp)=0
    · have zero : (printListTailSign auxiliary before).flags.zero=true := zeroIff.mpr nil
      unfold printListTailEmpty
      simp only [execute,conditionHolds,zero,if_true,setIp,if_pos nil]
      rw [signIp]
      rfl
    · have zero : (printListTailSign auxiliary before).flags.zero=false := by
        cases flag : (printListTailSign auxiliary before).flags.zero with
        | false => rfl
        | true => exact False.elim (nil (zeroIff.mp flag))
      unfold printListTailEmpty
      simp only [execute,conditionHolds,zero,Bool.false_eq_true,if_false,setIp,if_neg nil]
      rw [signIp]
      rfl
  have outCode : RuntimeCodeLoaded (printListTailEmpty auxiliary before) := by
    intro i bound
    simpa only [post.memory,post.segments] using code i bound
  exact ⟨bios_execution_steps run,run,outCode,post,target⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_tail_test_sign
#print axioms SectorLisp.X86.print_list_tail_test_zero
#print axioms SectorLisp.X86.print_list_tail_sign_ip
#print axioms SectorLisp.X86.print_list_tail_sign_execution
#print axioms SectorLisp.X86.print_list_tail_empty_execution
