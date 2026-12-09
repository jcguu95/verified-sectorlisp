import SectorLisp.X86.RuntimeEvlisNilFirstReturnRefinement
import SectorLisp.X86.KeyboardContextTransportKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisNilThinDraft

open ContextualFirmwareDesignDraft

/-- Actual TEST223/JZ225/XCHG249/RET250. False AF selects this existence
witness only; no invariant, DF or completed execution is an input. -/
theorem evlis_nil_four_admitted_first_return {Protected : Address → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {environment : Ptr} {before : State}
    (parent : RuntimeEvlisEntry semantic before limit reserve (.atom 0) environment) :
    AdmittedBiosUntil Protected (fun out => (before.regs .sp).toNat < (out.regs .sp).toNat)
      4 before (evlisNil2 false before) semantic.eval.world semantic.eval.world [] := by
  have nil : before.regs .di = 0 := parent.argumentsWord.trans (by decide)
  have testFrame := evlis_test_frame false before
  have dispatchFrame := evlis_dispatch_frame false before
  have testCode : RuntimeCodeLoaded (evlisTest false before) := parent.code
  have dispatchCode : RuntimeCodeLoaded (evlisDispatch false before) := by
    intro index inside
    simpa only [dispatchFrame.memory,dispatchFrame.segments] using parent.code index inside
  have zero : (evlisTest false before).flags.zero = true := (evlis_test_zero false before).mpr nil
  have dispatchIp : (evlisDispatch false before).ip = BitVec.ofNat 16 249 := by
    rw [evlis_dispatch_ip false parent.entry,zero]
    rfl
  have valueCode : RuntimeCodeLoaded (evlisNil1 false before) := dispatchCode
  have valueIp : (evlisNil1 false before).ip = BitVec.ofNat 16 250 := by
    change (evlisDispatch false before).ip+1 = BitVec.ofNat 16 250
    rw [dispatchIp]
    rfl
  have first : RuntimeCore.Step before (evlisTest false before) :=
    ⟨false,evlis_site_step parent.code .test parent.entry false⟩
  have second : RuntimeCore.Step (evlisTest false before) (evlisDispatch false before) :=
    ⟨false,evlis_site_step testCode .empty (evlis_test_ip false parent.entry) false⟩
  have third : RuntimeCore.Step (evlisDispatch false before) (evlisNil1 false before) :=
    ⟨false,evlis_site_step dispatchCode .returnValue dispatchIp false⟩
  have fourth : RuntimeCore.Step (evlisNil1 false before) (evlisNil2 false before) :=
    ⟨false,evlis_site_step valueCode .returnCaller valueIp false⟩
  have sp1 : (evlisTest false before).regs .sp = before.regs .sp := congrFun testFrame.registers .sp
  have sp2 : (evlisDispatch false before).regs .sp = before.regs .sp := congrFun dispatchFrame.registers .sp
  have sp3 : (evlisNil1 false before).regs .sp = before.regs .sp := by
    change (evlisDispatch false before).regs .sp = before.regs .sp
    exact sp2
  have returnedSp : (evlisNil2 false before).regs .sp = before.regs .sp+2 := by
    change (evlisNil1 false before).regs .sp+2 = before.regs .sp+2
    rw [sp3]
  have outside0 : OutsideInterpreterWriteFrame before (evlisTest false before) := by
    intro point outside
    exact congrFun testFrame.memory point
  have outside1 : OutsideInterpreterWriteFrame (evlisTest false before) (evlisDispatch false before) := by
    intro point outside
    exact congrFun (dispatchFrame.memory.trans testFrame.memory.symm) point
  have outside2 : OutsideInterpreterWriteFrame (evlisDispatch false before) (evlisNil1 false before) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (evlisNil1 false before) (evlisNil2 false before) := by
    intro point outside
    rfl
  have crossed : (before.regs .sp).toNat < ((evlisNil2 false before).regs .sp).toNat := by
    rw [returnedSp]
    change (before.regs .sp).toNat < ((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  exact .cpu (by omega) first outside0
    (.cpu (by rw [sp1]; omega) second outside1
      (.cpu (by rw [sp2]; omega) third outside2
        (.cpu (by rw [sp3]; omega) fourth outside3 (.done crossed))))

end SectorLisp.X86.FirmwareAdmittedEvlisNilThinDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisNilThinDraft.evlis_nil_four_admitted_first_return
