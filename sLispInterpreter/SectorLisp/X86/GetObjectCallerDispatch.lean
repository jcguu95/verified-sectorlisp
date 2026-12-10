import SectorLisp.X86.BiosExecutionPrefix
import SectorLisp.X86.GetObjectDispatch
import SectorLisp.X86.GetTokenSites
import SectorLisp.X86.BiosExecutionUntilInversion
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem read_compare_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (185+i))++suffix)=
      some (.base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))),2) := by
  cases suffix <;> rfl

private theorem read_branch_certificate (suffix : List Nat) :
    RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (187+i))++suffix)=
      some (.base (.base (.core (.branch .equal (BitVec.ofNat 16 99)))),2) := by
  cases suffix <;> rfl

private theorem read_caller_cpu_tail {count : Nat} {original st target out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    {instruction : RuntimeCore.Instruction} {length : Nat}
    (decoded : RuntimeCore.decode (fetch st)=some (instruction,length))
    (step : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some target)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=1+remaining ∧ RuntimeCore.Step st target ∧
      BiosExecutionUntil (internCallerBoundary original) remaining target out world after events := by
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (intern_caller_run_nonempty active run) run
  obtain ⟨auxiliary,transition⟩ := first
  have same : middle=target := Option.some.inj (transition.symm.trans (step auxiliary))
  rw [same] at tail
  exact ⟨remaining,by omega,⟨auxiliary,step auxiliary⟩,tail⟩

/-- Actual READ185 CMP /187 JE are extracted from the SAME complete caller
trace. SP guards force both instructions; pinned consumed-prefix decoding
retains the real branch and remaining first-return execution. Neither a
selected branch IP nor a separately observed two-step suffix is assumed. -/
theorem get_object_caller_until_dispatch {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=185)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (internCallerBoundary original) 2 st (getObjectDispatch st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (getObjectDispatch st) out world after events ∧
      ArchitectureCore.Steps 2 st (getObjectDispatch st) ∧
      RuntimeCodeLoaded (getObjectDispatch st) ∧ GetObjectDispatchPost st (getObjectDispatch st) ∧
      (getObjectDispatch st).regs .sp=original.regs .sp := by
  have compareDecoded := read_compare_certificate ((fetch st).drop 2)
  have compareConsumed := fetch_runtime_prefix code 185 2 entry (by decide) (by decide)
  rw [←compareConsumed,List.take_append_drop] at compareDecoded
  have compareStep : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some (getObjectCompare st) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window (instruction := .base (.base (.core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40)))))) (length := 2) code 185 2 entry (by decide) (by decide)
    exact read_compare_certificate
  have active := intern_caller_same_stack_active stack
  obtain ⟨firstCount,firstCost,first,firstTail⟩ := read_caller_cpu_tail compareDecoded compareStep active run
  have compareCode : RuntimeCodeLoaded (getObjectCompare st) := code
  have compareEntry : (getObjectCompare st).ip=187 := by
    change st.ip+2=187
    rw [entry]
    rfl
  have compareStack : (getObjectCompare st).regs .sp=original.regs .sp := stack
  have compareActive := intern_caller_same_stack_active compareStack
  have branchDecoded := read_branch_certificate ((fetch (getObjectCompare st)).drop 2)
  have branchConsumed := fetch_runtime_prefix compareCode 187 2 compareEntry (by decide) (by decide)
  rw [←branchConsumed,List.take_append_drop] at branchDecoded
  have branchStep : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary (getObjectCompare st)=some (getObjectDispatch st) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window (instruction := .base (.base (.core (.branch .equal (BitVec.ofNat 16 99))))) (length := 2) compareCode 187 2 compareEntry (by decide) (by decide)
    exact read_branch_certificate
  obtain ⟨remaining,secondCost,second,tail⟩ := read_caller_cpu_tail branchDecoded branchStep compareActive firstTail
  have guarded : BiosExecutionPrefix (internCallerBoundary original) 2 st (getObjectDispatch st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append (bios_prefix_cpu_one active first world)
      (bios_prefix_cpu_one compareActive second world)
  have full := get_object_dispatch_execution code entry world
  exact ⟨remaining,by omega,guarded,tail,full.1,full.2.2.1,full.2.2.2.1,
    (congrFun full.2.2.2.1.registers .sp).trans stack⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.get_object_caller_until_dispatch
