import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.CdrProcedurePost

namespace SectorLisp.X86.FirmwareAdmittedCdrTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- SOURCE ONLY. The actual SCASW/MOV/RET edges construct a SAME run first.
The semantic result is then supplied by the original represented CDR post. -/
theorem cdr_tail_admitted_first_return {Protected : Address → Prop} {st : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip = 384)
    (upper : (st.regs .sp).toNat+1 < 32768) (world : BiosWorld) :
    AdmittedBiosUntil Protected (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      3 st (cdrRun st) world world [] := by
  have code1 : RuntimeCodeLoaded (cdr1 st) := code
  have ip1 : (cdr1 st).ip = 385 := by
    change st.ip+1=385
    rw [entry]
    rfl
  have code2 : RuntimeCodeLoaded (car1 (cdr1 st)) := code1
  have ip2 : (car1 (cdr1 st)).ip = 387 := by
    simp [car1,execute,writeOperand,setReg,setIp,ip1]
  have first : RuntimeCore.Step st (cdr1 st) :=
    ⟨false,builtin_site_step code .cdrAdvance entry false⟩
  have second : RuntimeCore.Step (cdr1 st) (car1 (cdr1 st)) :=
    ⟨false,builtin_site_step code1 .carLoad ip1 false⟩
  have third : RuntimeCore.Step (car1 (cdr1 st)) (cdrRun st) :=
    ⟨false,builtin_site_step code2 .carReturn ip2 false⟩
  have sp1 : (cdr1 st).regs .sp = st.regs .sp := by
    simp [cdr1,FullCore.execute,scaswData,setReg,setFlags,setIp]
  have sp2 : (car1 (cdr1 st)).regs .sp = st.regs .sp := by
    have same : (car1 (cdr1 st)).regs .sp = (cdr1 st).regs .sp := rfl
    exact same.trans sp1
  have memory1 : (cdr1 st).memory = st.memory := rfl
  have memory2 : (car1 (cdr1 st)).memory = (cdr1 st).memory := rfl
  have memory3 : (cdrRun st).memory = (car1 (cdr1 st)).memory := rfl
  have outside : ∀ {a b : State}, b.memory=a.memory → OutsideInterpreterWriteFrame a b := by
    intro a b same point outsidePoint
    exact congrFun same point
  have stack : (cdrRun st).regs .sp = st.regs .sp+2 :=
    (car_result (cdr1 st)).2.2.1.trans (congrArg (fun value : Word => value+2) sp1)
  have crossed : (st.regs .sp).toNat < ((cdrRun st).regs .sp).toNat := by
    rw [stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    omega
  exact .cpu (by omega) first (outside memory1)
    (.cpu (by rw [sp1]; omega) second (outside memory2)
      (.cpu (by rw [sp2]; omega) third (outside memory3) (.done crossed)))

/-- Original CDR post, same finite run, and compatibility at the actual return.
No successful child trace or desired machine endpoint is a hypothesis. -/
theorem cdr_tail_admitted_original_post
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {st : State} {pointer car cdr : Ptr}
    (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr))
    (pointerWord : st.regs .di = encodePtr pointer) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 384)
    (upper : (st.regs .sp).toNat+1 < 32768)
    (initial : Compatible st semantic.world) :
    AdmittedBiosUntil Protected (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      3 st (cdrRun st) semantic.world semantic.world [] ∧
    ApplyProcedurePost semantic semantic st (cdrRun st) cdr ∧
    Compatible (cdrRun st) semantic.world := by
  have actual := cdr_tail_admitted_first_return (Protected := Protected) code entry upper semantic.world
  have post := (cdr_procedure_execution rep cell pointerWord forward code entry).2
  exact ⟨actual,post,admitted_until_compatible_new transport actual initial⟩

end SectorLisp.X86.FirmwareAdmittedCdrTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCdrTailDraft.cdr_tail_admitted_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedCdrTailDraft.cdr_tail_admitted_original_post
