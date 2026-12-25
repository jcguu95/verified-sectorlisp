import SectorLisp.X86.CdrBranch
import SectorLisp.X86.CdrProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem cdr_builtin_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem cdr_builtin_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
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

def cdrBuiltinTailRun (st : State) := cdrRun (cdrBranch8 st)

/-- The entire actual CDR builtin tail uses the semantic dispatch's exact low
interval: comparison/branch8 then real SCASW/MOV/RET3. DF0 is explicit; arbitrary
ES comparison bytes remain permitted and the represented DS CDR is returned. -/
theorem cdr_builtin_tail_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {pointer car cdr : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr))
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol = .cdr) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) (upper : (st.regs .sp).toNat+1 < 32768) :
    ArchitectureCore.Steps 11 st (cdrBuiltinTailRun st) ∧ ApplyProcedurePost semantic semantic st (cdrBuiltinTailRun st) cdr := by
  obtain ⟨low,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  have branchFrame := cdr_branch_frame st
  have tailFrame := builtin_control_apply_tail_frame rep code branchFrame
  have branch := cdr_branch_steps operatorWord low notPrint notRead notCar code entry
  have cdrIp := (cdr_branch_ips operatorWord low notPrint notRead notCar entry).2.2.2.2.2.2.2
  have actualCdr := cdr_procedure_execution tailFrame.representation cell
    ((congrFun branchFrame.registers .di).trans pointerWord) (branchFrame.direction.trans forward) tailFrame.code cdrIp
  exact ⟨cdr_builtin_append branch.1 actualCdr.1,apply_tail_apply_post_compose tailFrame actualCdr.2 upper⟩

/-- Every actual eleven-step tail, including noncanonical CDR tags, meets the
same current represented CDR and original caller return contract. -/
theorem cdr_builtin_tail_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {symbol : Nat} {pointer car cdr : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr))
    (pointerWord : st.regs .di = encodePtr pointer) (operatorWord : st.regs .ax = encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol = .cdr) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) (upper : (st.regs .sp).toNat+1 < 32768)
    (actual : ArchitectureCore.Steps 11 st out) : ApplyProcedurePost semantic semantic st out cdr := by
  obtain ⟨low,notPrint,notRead,notCar⟩ := builtin_cdr_kind_bounds kind
  obtain ⟨middle,branchTrace,cdrTrace⟩ := cdr_builtin_split (n := 8) (m := 3) actual
  have branch := cdr_branch_steps operatorWord low notPrint notRead notCar code entry
  have same := branch.2 middle branchTrace
  subst middle
  have frame := builtin_control_apply_tail_frame rep code (cdr_branch_frame st)
  have cdrIp := (cdr_branch_ips operatorWord low notPrint notRead notCar entry).2.2.2.2.2.2.2
  have same := (cdr_steps frame.code cdrIp).2 out cdrTrace
  rw [same]
  exact (cdr_builtin_tail_execution rep cell pointerWord operatorWord kind forward code entry upper).2

end SectorLisp.X86

#print axioms SectorLisp.X86.cdr_builtin_tail_execution
#print axioms SectorLisp.X86.cdr_builtin_tail_actual_post
