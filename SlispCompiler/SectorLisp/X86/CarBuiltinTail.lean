import SectorLisp.X86.CarBranch
import SectorLisp.X86.CarMachine
import SectorLisp.X86.BuiltinReturnPost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem car_builtin_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem car_builtin_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixTrace,suffix⟩ := ih tail
      exact ⟨middle,.succ first prefixTrace,suffix⟩

/-- The real MOV385/RET387 frame meets the primitive return contract. -/
theorem car_builtin_return_frame (st : State) : BuiltinReturnFrame st (car2 st) := by
  have frame := car_result st
  exact ⟨frame.2.1,frame.2.2.1,frame.2.2.2.1,frame.2.2.2.2.1,frame.2.2.2.2.2.2,
    congrArg (fun flags => flags.direction) frame.2.2.2.2.2.1,
    congrArg (fun flags => flags.interrupt) frame.2.2.2.2.2.1,
    congrArg (fun flags => flags.trap) frame.2.2.2.2.2.1⟩

def carBuiltinTailRun (st : State) := car2 (carBranch6 st)

/-- The full eight-step CAR builtin tail: three actual CMP/JE pairs followed
by real MOV/RET. Current heap-aware fetch supplies CAR, including explicitly
represented atomic fields; the original caller slot survives the comparisons. -/
theorem car_builtin_tail_execution {semantic : AssemblyLisp.EvalState} {st : State} {pointer value rest : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (value,rest))
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = 34)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) (upper : (st.regs .sp).toNat+1 < 32768) :
    ArchitectureCore.Steps 8 st (carBuiltinTailRun st) ∧
    ApplyProcedurePost semantic semantic st (carBuiltinTailRun st) value := by
  have branchFrame := car_branch_frame st
  have tailFrame := builtin_control_apply_tail_frame rep code branchFrame
  have branch := car_branch_steps operatorWord code entry
  have carIp := (car_branch_ips operatorWord entry).2.2.2.2.2
  have actualCar := car_execution tailFrame.representation cell
    ((congrFun branchFrame.registers .di).trans pointerWord) tailFrame.code carIp
  have carPost := builtin_return_apply_post tailFrame.representation tailFrame.code
    (car_builtin_return_frame (carBranch6 st)) actualCar.2.1.resultWord actualCar.2.1.resultBound
  exact ⟨car_builtin_append branch.1 actualCar.1,apply_tail_apply_post_compose tailFrame carPost upper⟩

/-- Every observed eight-step CAR tail returns the same represented CAR and
real original procedure post, with no assumed primitive result. -/
theorem car_builtin_tail_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {pointer value rest : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (value,rest))
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = 34)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) (upper : (st.regs .sp).toNat+1 < 32768)
    (actual : ArchitectureCore.Steps 8 st out) : ApplyProcedurePost semantic semantic st out value := by
  obtain ⟨middle,branchTrace,carTrace⟩ := car_builtin_split (n := 6) (m := 2) actual
  have branch := car_branch_steps operatorWord code entry
  have same := branch.2 middle branchTrace
  subst middle
  have frame := builtin_control_apply_tail_frame rep code (car_branch_frame st)
  have carIp := (car_branch_ips operatorWord entry).2.2.2.2.2
  have carExact := car_steps frame.code carIp
  have same := carExact.2.2 out carTrace
  rw [same]
  exact (car_builtin_tail_execution rep cell pointerWord operatorWord code entry upper).2

end SectorLisp.X86

#print axioms SectorLisp.X86.car_builtin_return_frame
#print axioms SectorLisp.X86.car_builtin_tail_execution
#print axioms SectorLisp.X86.car_builtin_tail_actual_post
