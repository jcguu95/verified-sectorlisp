import SectorLisp.X86.AdmittedEvlisDispatchKernelCheck
import SectorLisp.X86.AdmittedEvlisCpuHeadKernelCheck
import SectorLisp.X86.AdmittedEvlisPrepPrefixKernelCheck
import SectorLisp.X86.AdmittedEvlisTailPrefixKernelCheck
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisDispatchObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. Exact public Evlis head30 and non-NIL prefix61
are host providers. The TEST auxiliary is extracted from this SAME run. -/
theorem admitted_evlis_non_nil_two_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before actual : State} {ceiling count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (code : RuntimeCodeLoaded before) (entry : before.ip=223)
    (nonzero : before.regs .di≠0) (bounded : (before.regs .sp).toNat≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        2 before (evlisDispatch auxiliary before) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evlisDispatch auxiliary before) actual world after events ∧
      Compatible (evlisDispatch auxiliary before) world ∧ RuntimeCodeLoaded (evlisDispatch auxiliary before) ∧
      (evlisDispatch auxiliary before).ip=227 ∧ EvlisControlFrame before (evlisDispatch auxiliary before) := by
  have active0 : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  obtain ⟨auxiliary,count1,cost1,outside1,tail1⟩ :=
    FirmwareAdmittedEvlisHeadDraft.admitted_evlis_until_cpu_head code .test entry active0 run
  change AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
    count1 (evlisTest auxiliary before) actual world after events at tail1
  have testCode : RuntimeCodeLoaded (evlisTest auxiliary before) := code
  have testSp : (evlisTest auxiliary before).regs .sp=before.regs .sp :=
    congrFun (evlis_test_frame auxiliary before).registers .sp
  have active1 : ¬ceiling<((evlisTest auxiliary before).regs .sp).toNat := by
    rw [testSp]
    exact active0
  obtain ⟨branchAuxiliary,remaining,cost2,outside2,tail2⟩ :=
    FirmwareAdmittedEvlisHeadDraft.admitted_evlis_until_cpu_head
      testCode .empty (evlis_test_ip auxiliary entry) active1 tail1
  have fixedBranch : RuntimeCore.execute branchAuxiliary (evlisSiteInstruction .empty)
      (evlisSiteLength .empty) (evlisTest auxiliary before)=evlisDispatch auxiliary before := rfl
  rw [fixedBranch] at tail2
  obtain ⟨actualPrefix,runtime,cpu,finalCode,finalIp,frame⟩ :=
    FirmwareAdmittedEvlisDispatchPrefixDraft.admitted_evlis_non_nil_two_prefix
      (Protected := Protected) (ceiling := ceiling) world auxiliary code entry nonzero bounded
  exact ⟨auxiliary,remaining,(by omega),actualPrefix,tail2,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,finalCode,finalIp,frame⟩

end SectorLisp.X86.FirmwareAdmittedEvlisDispatchObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisDispatchObservedDraft.admitted_evlis_non_nil_two_observed_suffix
namespace SectorLisp.X86.FirmwareAdmittedEvlisPrepObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. Host supplies genuine Evlis prep-prefix74 and
   preferred FullCore-head/suffix66 (three-token alpha version r1465-root).
   Original setup bounds construct the real prefix; only the SAME run is consumed. -/
theorem admitted_evlis_prep_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before actual : State} {heap : Heap} {next ceiling count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (rep : MachineHeap before heap next)
    (code : RuntimeCodeLoaded before) (entry : before.ip=227)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        3 before (evlisPrep3 before) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evlisPrep3 before) actual world after events ∧
      Compatible (evlisPrep3 before) world ∧ MachineHeap (evlisPrep3 before) heap next ∧
      RuntimeCodeLoaded (evlisPrep3 before) ∧ (evlisPrep3 before).ip=409 ∧
      (evlisPrep3 before).regs .sp=before.regs .sp-2-2 ∧
      loadWord (evlisPrep3 before) .ss ((evlisPrep3 before).regs .sp)=234 ∧
      FullCore.Steps 3 before (evlisPrep3 before) ∧ RuntimeCore.Steps 3 before (evlisPrep3 before) := by
  obtain ⟨actualPrefix,full,runtime,heapRep,finalCode,finalIp,finalSp,returnWord⟩ :=
    FirmwareAdmittedEvlisPrepPrefixDraft.admitted_evlis_prep_three_prefix
      (Protected := Protected) (ceiling := ceiling) world rep code entry cs ss lower upper bounded
  obtain ⟨remaining,cost,last⟩ :=
    FirmwareAdmittedFullCpuHeadDraft.admitted_full_prefix_suffix full actualPrefix run
  exact ⟨remaining,cost,actualPrefix,last,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,
    heapRep,finalCode,finalIp,finalSp,returnWord,full,runtime⟩

end SectorLisp.X86.FirmwareAdmittedEvlisPrepObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisPrepObservedDraft.admitted_evlis_prep_three_observed_suffix
namespace SectorLisp.X86.FirmwareAdmittedEvlisTailObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. Host supplies genuine Evlis tail-prefix91 and
   preferred FullCore-head/suffix66 (three-token alpha version r1465-root).
   Original tail bounds construct the real prefix; only the SAME run is consumed. -/
theorem admitted_evlis_tail_three_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {before actual : State} {heap : Heap} {next ceiling count : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world) (rep : MachineHeap before heap next)
    (code : RuntimeCodeLoaded before) (entry : before.ip=234)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (run : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ remaining : Nat, count=3+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        3 before (evlisTailPrep3 before) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (evlisTailPrep3 before) actual world after events ∧
      Compatible (evlisTailPrep3 before) world ∧ MachineHeap (evlisTailPrep3 before) heap next ∧
      RuntimeCodeLoaded (evlisTailPrep3 before) ∧ (evlisTailPrep3 before).ip=223 ∧
      (evlisTailPrep3 before).regs .sp=before.regs .sp-2 ∧
      loadWord (evlisTailPrep3 before) .ss ((evlisTailPrep3 before).regs .sp)=239 ∧
      FullCore.Steps 3 before (evlisTailPrep3 before) ∧ RuntimeCore.Steps 3 before (evlisTailPrep3 before) := by
  obtain ⟨actualPrefix,full,runtime,heapRep,finalCode,finalIp,finalSp,returnWord⟩ :=
    FirmwareAdmittedEvlisTailPrefixDraft.admitted_evlis_tail_three_prefix
      (Protected := Protected) (ceiling := ceiling) world rep code entry cs ss lower upper bounded
  obtain ⟨remaining,cost,last⟩ :=
    FirmwareAdmittedFullCpuHeadDraft.admitted_full_prefix_suffix full actualPrefix run
  exact ⟨remaining,cost,actualPrefix,last,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,
    heapRep,finalCode,finalIp,finalSp,returnWord,full,runtime⟩

end SectorLisp.X86.FirmwareAdmittedEvlisTailObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailObservedDraft.admitted_evlis_tail_three_observed_suffix
