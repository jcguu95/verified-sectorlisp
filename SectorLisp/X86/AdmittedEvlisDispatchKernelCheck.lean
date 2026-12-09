import SectorLisp.X86.EvlisMachine
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisDispatchPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/-- The two actual TEST/JZ edges retain any supplied TEST auxiliary.
DI nonzero determines ZF and IP227, not a desired callee output. -/
theorem admitted_evlis_non_nil_two_prefix {Protected : Address → Prop}
    {before : State} {ceiling : Nat} (world : BiosWorld) (auxiliary : Bool)
    (code : RuntimeCodeLoaded before) (entry : before.ip=223)
    (nonzero : before.regs .di≠0) (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 before (evlisDispatch auxiliary before) world world [] ∧
    RuntimeCore.Steps 2 before (evlisDispatch auxiliary before) ∧
    ArchitectureCore.Steps 2 before (evlisDispatch auxiliary before) ∧
    RuntimeCodeLoaded (evlisDispatch auxiliary before) ∧
    (evlisDispatch auxiliary before).ip=227 ∧
    EvlisControlFrame before (evlisDispatch auxiliary before) := by
  have testFrame := evlis_test_frame auxiliary before
  have frame := evlis_dispatch_frame auxiliary before
  have testCode : RuntimeCodeLoaded (evlisTest auxiliary before) := code
  have zero : (evlisTest auxiliary before).flags.zero=false := by
    cases value : (evlisTest auxiliary before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((evlis_test_zero auxiliary before).mp value))
  have typedIp : (evlisDispatch auxiliary before).ip=BitVec.ofNat 16 227 := by
    rw [evlis_dispatch_ip auxiliary entry,zero]
    rfl
  have first : RuntimeCore.Step before (evlisTest auxiliary before) :=
    ⟨auxiliary,evlis_site_step code .test entry auxiliary⟩
  have second : RuntimeCore.Step (evlisTest auxiliary before) (evlisDispatch auxiliary before) :=
    ⟨false,evlis_site_step testCode .empty (evlis_test_ip auxiliary entry) false⟩
  have testSp : (evlisTest auxiliary before).regs .sp=before.regs .sp :=
    congrFun testFrame.registers .sp
  have active0 : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((evlisTest auxiliary before).regs .sp).toNat := by
    rw [testSp]
    exact active0
  have outside0 : OutsideInterpreterWriteFrame before (evlisTest auxiliary before) := by
    intro point outside
    exact congrFun testFrame.memory point
  have outside1 : OutsideInterpreterWriteFrame (evlisTest auxiliary before)
      (evlisDispatch auxiliary before) := by
    intro point outside
    exact congrFun (frame.memory.trans testFrame.memory.symm) point
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 before (evlisDispatch auxiliary before) world world [] :=
    .cpu active0 first outside0 (.cpu active1 second outside1 (.zero _ _))
  have runtime : RuntimeCore.Steps 2 before (evlisDispatch auxiliary before) :=
    .succ first (.succ second (.zero _))
  have finalCode : RuntimeCodeLoaded (evlisDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨actualPrefix,runtime,evlis_dispatch_steps code entry auxiliary,finalCode,
    typedIp.trans (by decide),frame⟩

end SectorLisp.X86.FirmwareAdmittedEvlisDispatchPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisDispatchPrefixDraft.admitted_evlis_non_nil_two_prefix
