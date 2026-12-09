import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.CdrProcedurePost

namespace SectorLisp.X86.FirmwareAdmittedCarTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/-- SOURCE ONLY: the real MOV385 and RET387 construct the same contextual run. -/
theorem car_tail_admitted_first_return {Protected : Address → Prop} {st : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip = 385)
    (upper : (st.regs .sp).toNat+1 < 32768) (world : BiosWorld) :
    AdmittedBiosUntil Protected (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      2 st (car2 st) world world [] := by
  have code1 : RuntimeCodeLoaded (car1 st) := code
  have ip1 : (car1 st).ip = 387 := by
    simp [car1,execute,writeOperand,setReg,setIp,entry]
  have first : RuntimeCore.Step st (car1 st) :=
    ⟨false,builtin_site_step code .carLoad entry false⟩
  have second : RuntimeCore.Step (car1 st) (car2 st) :=
    ⟨false,builtin_site_step code1 .carReturn ip1 false⟩
  have sp1 : (car1 st).regs .sp = st.regs .sp := rfl
  have memory1 : (car1 st).memory = st.memory := rfl
  have memory2 : (car2 st).memory = (car1 st).memory := rfl
  have outside : ∀ {a b : State}, b.memory=a.memory → OutsideInterpreterWriteFrame a b := by
    intro a b same point outsidePoint
    exact congrFun same point
  have crossed : (st.regs .sp).toNat < ((car2 st).regs .sp).toNat := by
    rw [(car_result st).2.2.1]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    omega
  exact .cpu (by omega) first (outside memory1)
    (.cpu (by rw [sp1]; omega) second (outside memory2) (.done crossed))

/-- The represented original CAR post and compatibility use the constructed run. -/
theorem car_tail_admitted_original_post
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {st : State} {pointer value rest : Ptr}
    (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic pointer = some (value,rest))
    (pointerWord : st.regs .di = encodePtr pointer)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 385)
    (upper : (st.regs .sp).toNat+1 < 32768)
    (initial : Compatible st semantic.world) :
    AdmittedBiosUntil Protected (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      2 st (car2 st) semantic.world semantic.world [] ∧
    ApplyProcedurePost semantic semantic st (car2 st) value ∧
    Compatible (car2 st) semantic.world := by
  have actual := car_tail_admitted_first_return (Protected := Protected) code entry upper semantic.world
  have raw := car_execution rep cell pointerWord code entry
  have post := readonly_assoc_apply_post raw.2.2.1 code raw.2.1
  exact ⟨actual,post,admitted_until_compatible_new transport actual initial⟩

end SectorLisp.X86.FirmwareAdmittedCarTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCarTailDraft.car_tail_admitted_first_return
#print axioms SectorLisp.X86.FirmwareAdmittedCarTailDraft.car_tail_admitted_original_post
