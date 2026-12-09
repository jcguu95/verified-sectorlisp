import SectorLisp.X86.AdmittedConsStoreFramesKernelCheck
import SectorLisp.X86.RuntimeGc

namespace SectorLisp.X86.FirmwareAdmittedConsTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedConsStoreFrameDraft

/- NONIMPORT BODY: requires the real RuntimeGc public certificates and the
small two-store frame component. Original ConsLayout derives all code/space
and SP resources; no future module or successful machine trace is assumed. -/
theorem cons_six_admitted_first_return {Protected : Address → Prop} {st : State}
    (layout : ConsLayout st) (loaded : RuntimeCodeLoaded st) (ip : st.ip = 240)
    (world : BiosWorld) :
    AdmittedBiosUntil Protected (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      6 st (cons6 st) world world [] ∧
    Steps 6 st (cons6 st) ∧ RuntimeCore.Steps 6 st (cons6 st) ∧
    RuntimeCodeLoaded (cons6 st) ∧ (cons6 st).ip = loadWord st .ss (st.regs .sp) ∧
    (cons6 st).regs .sp = st.regs .sp+2 := by
  have space := cons_space_of_layout layout
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cons_runtime_loaded loaded space
  have ip1 : (cons1 st).ip = 242 := by x86_cons_simp; rw [ip]; rfl
  have ip2 : (cons2 st).ip = 244 := by x86_cons_simp; rw [ip]; rfl
  have ip3 : (cons3 st).ip = 246 := by x86_cons_simp; rw [ip]; rfl
  have ip4 : (cons4 st).ip = 249 := by x86_cons_simp; rw [ip]; rfl
  have ip5 : (cons5 st).ip = 250 := by x86_cons_simp; rw [ip]; rfl
  have s0 : step st=some (cons1 st) :=
    step_runtime_loaded (instruction := .xchgReg .di .cx) (length := 2)
      loaded 240 ip (by decide) cons_window_0
  have s1 : step (cons1 st)=some (cons2 st) :=
    step_runtime_loaded (instruction := .mov (.memory ⟨some .di,none,0,.ds⟩) (.reg .cx)) (length := 2)
      l1 242 ip1 (by decide) cons_window_1
  have s2 : step (cons2 st)=some (cons3 st) :=
    step_runtime_loaded (instruction := .mov (.memory ⟨some .bx,some .di,0,.ds⟩) (.reg .ax)) (length := 2)
      l2 244 ip2 (by decide) cons_window_2
  have s3 : step (cons3 st)=some (cons4 st) :=
    step_runtime_loaded (instruction := .lea .cx ⟨some .di,none,4,.ds⟩) (length := 3)
      l3 246 ip3 (by decide) cons_window_3
  have s4 : step (cons4 st)=some (cons5 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .di) (length := 1)
      l4 249 ip4 (by decide) cons_window_4
  have s5 : step (cons5 st)=some (cons6 st) :=
    step_runtime_loaded (instruction := .ret) (length := 1)
      l5 250 ip5 (by decide) cons_window_5
  have sp1 : (cons1 st).regs .sp = st.regs .sp := rfl
  have sp2 : (cons2 st).regs .sp = st.regs .sp := rfl
  have sp3 : (cons3 st).regs .sp = st.regs .sp := rfl
  have sp4 : (cons4 st).regs .sp = st.regs .sp := rfl
  have sp5 : (cons5 st).regs .sp = st.regs .sp := rfl
  have runtime0 : RuntimeCore.Step st (cons1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have runtime1 : RuntimeCore.Step (cons1 st) (cons2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have runtime2 : RuntimeCore.Step (cons2 st) (cons3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have runtime3 : RuntimeCore.Step (cons3 st) (cons4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s3 false⟩
  have runtime4 : RuntimeCore.Step (cons4 st) (cons5 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s4 false⟩
  have runtime5 : RuntimeCore.Step (cons5 st) (cons6 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s5 false⟩
  have outside0 : OutsideInterpreterWriteFrame st (cons1 st) := by
    intro point outside
    rfl
  have outside1 : OutsideInterpreterWriteFrame (cons1 st) (cons2 st) := cons_first_store_outside layout
  have outside2 : OutsideInterpreterWriteFrame (cons2 st) (cons3 st) := cons_second_store_outside layout
  have outside3 : OutsideInterpreterWriteFrame (cons3 st) (cons4 st) := by
    intro point outside
    rfl
  have outside4 : OutsideInterpreterWriteFrame (cons4 st) (cons5 st) := by
    intro point outside
    rfl
  have outside5 : OutsideInterpreterWriteFrame (cons5 st) (cons6 st) := by
    intro point outside
    rfl
  have stack : (cons6 st).regs .sp = st.regs .sp+2 := cons6_regs st .sp
  have crossed : (st.regs .sp).toNat < ((cons6 st).regs .sp).toNat := by
    rw [stack]
    have two : (2 : Word).toNat = 2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    have upper := layout.stackUpper
    omega
  have actual : AdmittedBiosUntil Protected
      (fun out => (st.regs .sp).toNat < (out.regs .sp).toNat)
      6 st (cons6 st) world world [] :=
    .cpu (by omega) runtime0 outside0
      (.cpu (by rw [sp1]; omega) runtime1 outside1
        (.cpu (by rw [sp2]; omega) runtime2 outside2
          (.cpu (by rw [sp3]; omega) runtime3 outside3
            (.cpu (by rw [sp4]; omega) runtime4 outside4
              (.cpu (by rw [sp5]; omega) runtime5 outside5 (.done crossed))))))
  have runtime : RuntimeCore.Steps 6 st (cons6 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.succ runtime4
      (.succ runtime5 (.zero _))))))
  exact ⟨actual,cons_runtime_steps loaded ip space,runtime,l6,cons_return space,stack⟩

end SectorLisp.X86.FirmwareAdmittedConsTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsTailDraft.cons_six_admitted_first_return
