import SectorLisp.X86.PrintArgumentsSites

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def printArgumentsExchange (before : State) : State := execute (.xchgReg .di .si) 2 before

def printArgumentsTest (auxiliary : Bool) (before : State) : State :=
  RuntimeCore.execute auxiliary (printArgumentsSiteInstruction .testMarker) 2 (printArgumentsExchange before)

def printArgumentsBranch (auxiliary : Bool) (before : State) : State :=
  execute (.branch .notEqual (BitVec.ofNat 16 5)) 2 (printArgumentsTest auxiliary before)

structure PrintArgumentsControlPost (before out : State) : Prop where
  source : out.regs .si=before.regs .di
  marker : out.regs .di=before.regs .si
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

private structure PrintArgumentBranchFrame (before out : State) : Prop where
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : out.regs=before.regs
  flags : out.flags=before.flags

private theorem arguments_branch_frame (before : State) :
    PrintArgumentBranchFrame before (execute (.branch .notEqual (BitVec.ofNat 16 5)) 2 before) := by
  change PrintArgumentBranchFrame before
    (if conditionHolds before.flags .notEqual then
      setIp (setIp before (before.ip+2)) (before.ip+2+BitVec.ofNat 16 5)
    else setIp before (before.ip+2))
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- TEST DI uses the original argument-list marker after XCHG, not the
first object pointer. Its zero flag follows that actual machine word. -/
theorem print_arguments_test_zero (auxiliary : Bool) (before : State) :
    (printArgumentsTest auxiliary before).flags.zero=true ↔ before.regs .si=0 := by
  change (((before.regs .si &&& before.regs .si) == 0)=true) ↔ _
  have same : before.regs .si &&& before.regs .si=before.regs .si := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same]
  exact beq_iff_eq

/-- Actual exchange159/test161/branch163 reach165 for a zero original
argument marker and170 otherwise. Only the former proceeds to initial CR;
SI always contains the original DI first-argument value. -/
theorem print_arguments_dispatch_execution {before : State} (code : RuntimeCodeLoaded before)
    (entry : before.ip=159) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 3 before (printArgumentsBranch auxiliary before) ∧
    BiosExecution 3 before (printArgumentsBranch auxiliary before) world world [] ∧
    RuntimeCodeLoaded (printArgumentsBranch auxiliary before) ∧
    PrintArgumentsControlPost before (printArgumentsBranch auxiliary before) ∧
    (printArgumentsBranch auxiliary before).ip=if before.regs .si=0 then 165 else 170 := by
  have exchangeIp : (printArgumentsExchange before).ip=161 := by
    change before.ip+2=161
    rw [entry]
    rfl
  have testIp : (printArgumentsTest auxiliary before).ip=163 := by
    change (printArgumentsExchange before).ip+2=163
    rw [exchangeIp]
    rfl
  have exchangeCode : RuntimeCodeLoaded (printArgumentsExchange before) := code
  have testCode : RuntimeCodeLoaded (printArgumentsTest auxiliary before) := code
  have first : RuntimeCore.Step before (printArgumentsExchange before) :=
    ⟨false,print_arguments_site_step code .exchange entry false⟩
  have second : RuntimeCore.Step (printArgumentsExchange before) (printArgumentsTest auxiliary before) :=
    ⟨auxiliary,print_arguments_site_step exchangeCode .testMarker exchangeIp auxiliary⟩
  have third : RuntimeCore.Step (printArgumentsTest auxiliary before) (printArgumentsBranch auxiliary before) :=
    ⟨false,print_arguments_site_step testCode .branch testIp false⟩
  have cpu : RuntimeCore.Steps 3 before (printArgumentsBranch auxiliary before) :=
    .succ first (.succ second (.succ third (.zero _)))
  have frame := arguments_branch_frame (printArgumentsTest auxiliary before)
  have registers : ∀ reg, reg ≠ .si → reg ≠ .di → (printArgumentsBranch auxiliary before).regs reg=before.regs reg := by
    intro reg notSi notDi
    change (execute (.branch .notEqual (BitVec.ofNat 16 5)) 2 (printArgumentsTest auxiliary before)).regs reg=before.regs reg
    rw [frame.registers]
    simp [printArgumentsTest,printArgumentsExchange,printArgumentsSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,execute,wordTestData,setFlags,setReg,setIp,notSi,notDi]
  have post : PrintArgumentsControlPost before (printArgumentsBranch auxiliary before) :=
    ⟨(congrFun frame.registers .si).trans (by rfl),(congrFun frame.registers .di).trans (by rfl),
      frame.memory,frame.segments,registers,congrArg (fun f => f.direction) frame.flags,
      congrArg (fun f => f.interrupt) frame.flags,congrArg (fun f => f.trap) frame.flags⟩
  have target : (printArgumentsBranch auxiliary before).ip=if before.regs .si=0 then 165 else 170 := by
    by_cases zero : before.regs .si=0
    · have flag : (printArgumentsTest auxiliary before).flags.zero=true :=
        (print_arguments_test_zero auxiliary before).mpr zero
      unfold printArgumentsBranch
      simp only [execute,conditionHolds,flag,Bool.not_true,Bool.false_eq_true,if_false,setIp,if_pos zero]
      rw [testIp]
      rfl
    · have flag : (printArgumentsTest auxiliary before).flags.zero=false := by
        cases observed : (printArgumentsTest auxiliary before).flags.zero with
        | false => rfl
        | true => exact False.elim (zero ((print_arguments_test_zero auxiliary before).mp observed))
      unfold printArgumentsBranch
      simp only [execute,conditionHolds,flag,Bool.not_false,if_true,setIp,if_neg zero]
      rw [testIp]
      rfl
  have outCode : RuntimeCodeLoaded (printArgumentsBranch auxiliary before) := by
    intro i inside
    simpa only [post.memory,post.segments] using code i inside
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios_execution_base_steps cpu world,outCode,post,target⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_test_zero
#print axioms SectorLisp.X86.print_arguments_dispatch_execution
