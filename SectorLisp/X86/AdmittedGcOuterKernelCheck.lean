import SectorLisp.X86.GcCollectionStackBudget
import SectorLisp.X86.GcCopyStackBudget
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.GcStackPrefixEntry
import SectorLisp.X86.GcContinue
import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.GcFinish
import SectorLisp.X86.GcCollectionStackPieces

namespace SectorLisp.X86.FirmwareAdmittedGcCarDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY_UNCOMPILED. Actual car recursion entry only. Both stack-store
   frames follow from the original derived layouts. No child success, saved
   machine endpoint, per-edge frame hypothesis or firmware environment is used. -/

/-- The actual PUSH at308 preserves memory outside the boot segment. -/
theorem gc_enter_push_actual_outside {st : State}
    (layout : StackWordLayout (gcEnter2 st) ((gcEnter2 st).regs .sp-2)) :
    OutsideInterpreterWriteFrame (gcEnter2 st) (gcEnter3 st) := by
  have frame := store_word_outside (gcEnter2 st) .ss layout.ss
    ((gcEnter2 st).regs .sp-2)
    (readOperand (gcEnter2 st) (.memory ⟨some .bx,some .di,0,.ds⟩))
    (stack_word_bounds layout).1
  intro point outside
  exact frame point outside

/-- The actual CALL at312 uses the second stack slot, relative to the actual
   post-PUSH/post-car memory. The earlier saved cdr is retained outside it. -/
theorem gc_enter_call_actual_outside {st : State}
    (layout : StackWordLayout (gcEnter4 st) ((gcEnter4 st).regs .sp-2)) :
    OutsideInterpreterWriteFrame (gcEnter4 st) (gcEnter5 st) := by
  have frame := store_word_outside (gcEnter4 st) .ss layout.ss
    ((gcEnter4 st).regs .sp-2) ((gcEnter4 st).ip+3)
    (stack_word_bounds layout).1
  intro point outside
  exact frame point outside

/-- CMP/JB/PUSH/read-car/CALL yields the actual recursive car entry. The
   supplied stage ceiling only transports the original parent SP bound. This
   theorem constructs a prefix, not a successful recursive child or return. -/
theorem admitted_gc_enter_car_five_prefix {Protected : Address → Prop}
    {st : State} {h : Heap} {mark base next ceiling : Nat} (world : BiosWorld)
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip=304) (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a=some (p,q)) (inSource : a<base) (newCell : mark≤a)
    (root : st.regs .di=encodeCell a) (dx : st.regs .dx=encodeCell mark)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      5 st (gcEnter5 st) world world [] ∧
    Steps 5 st (gcEnter5 st) ∧ RuntimeCore.Steps 5 st (gcEnter5 st) ∧
    StagedHeap (gcEnter5 st) h mark base next ∧ RuntimeCodeLoaded (gcEnter5 st) ∧
    (gcEnter5 st).ip=304 ∧ (gcEnter5 st).regs .di=encodePtr p ∧
    (gcEnter5 st).regs .sp=st.regs .sp-4 := by
  have baseBound : base < 8192 := by have := heap.lower; have := heap.capacity; omega
  have test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root, dx]
    intro lt
    have old := (gc_unsigned_test baseBound heap.order (p := .cell a) inSource).1 lt
    change a < mark at old
    omega
  have regs2 := gc_enter2_regs test
  have seg2 := gc_enter2_segments test
  have ip1 : (gcEnter1 st).ip = 306 := by change st.ip + 2 = 306; rw [entry]; rfl
  have ip2 : (gcEnter2 st).ip = 308 := by
    rw [gcEnter2_not_taken test]
    change (gcEnter1 st).ip + 2 = 308; rw [ip1]; rfl
  have ip3 : (gcEnter3 st).ip = 310 := by
    change (gcEnter2 st).ip + 2 = 310; rw [ip2]; rfl
  have ip4 : (gcEnter4 st).ip = 312 := by
    change (gcEnter3 st).ip + 2 = 312; rw [ip3]; rfl
  have ip5 : (gcEnter5 st).ip = 304 := by
    change (gcEnter4 st).ip + 3 + BitVec.ofNat 16 0xfff5 = 304
    rw [ip4]; rfl
  have code1 : RuntimeCodeLoaded (gcEnter1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcEnter2 st) := by
    rw [gcEnter2_not_taken test]
    exact runtimeCode_setIp code1 _
  have stage2 : StagedHeap (gcEnter2 st) h mark base next :=
    stagedHeap_frame heap (congrFun seg2 .ds) (gc_enter2_memory test) (congrFun regs2 .cx)
  have stack2 : StackWordLayout (gcEnter2 st) ((gcEnter2 st).regs .sp - 2) := by
    apply stack_decrement_layout (d := 2)
    · rw [seg2]; exact resources.cs
    · rw [seg2]; exact resources.ss
    · rw [regs2]; have := resources.lower; omega
    · rw [regs2]; exact resources.upper
  have stage3 : StagedHeap (gcEnter3 st) h mark base next := push_stagedHeap stage2 stack2 (.memory ⟨some .bx, some .di, 0, .ds⟩) 2
  have code3 : RuntimeCodeLoaded (gcEnter3 st) := push_runtime_loaded code2 stack2 (.memory ⟨some .bx, some .di, 0, .ds⟩) 2
  have regs3 : (gcEnter3 st).regs .di = encodeCell a := by
    change (gcEnter2 st).regs .di = encodeCell a
    rw [regs2]; exact root
  have fields3 : MachineCell (gcEnter3 st) (encodeCell a) (encodePtr p) (encodePtr q) := by
    simpa only [if_pos inSource] using stage3.encoded a p q source
  have car4 : (gcEnter4 st).regs .di = encodePtr p := by
    change loadWord (gcEnter3 st) .ds ((gcEnter3 st).regs .di + 0 + 0) = encodePtr p
    simpa [regs3] using fields3.1
  have stage4 : StagedHeap (gcEnter4 st) h mark base next :=
    stagedHeap_frame stage3 rfl rfl rfl
  have code4 : RuntimeCodeLoaded (gcEnter4 st) := runtimeCode_setReg (runtimeCode_setIp code3 _) _ _
  have sp4 : (gcEnter4 st).regs .sp = st.regs .sp - 2 := by
    change (gcEnter2 st).regs .sp - 2 = st.regs .sp - 2
    rw [regs2]
  have spNat : (st.regs .sp - 2).toNat = (st.regs .sp).toNat - 2 := by
    change (st.regs .sp-BitVec.ofNat 16 2).toNat=(st.regs .sp).toNat-2
    exact word_decrement_toNat (st.regs .sp) 2 (by have lower := resources.lower; omega)
  have stack4 : StackWordLayout (gcEnter4 st) ((gcEnter4 st).regs .sp - 2) := by
    apply stack_decrement_layout (d := 2)
    · change (gcEnter2 st).segments .cs = 0x7c0
      rw [seg2]; exact resources.cs
    · change (gcEnter2 st).segments .ss = 0x7c0
      rw [seg2]; exact resources.ss
    · rw [sp4, spNat]
      have := resources.lower; omega
    · rw [sp4, spNat]
      have := resources.upper; omega
  have stage5 := call_stagedHeap stage4 stack4 (BitVec.ofNat 16 0xfff5) 3
  have code5 := call_runtime_loaded code4 stack4 (BitVec.ofNat 16 0xfff5) 3
  have sp1 : (gcEnter1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcEnter2 st).regs .sp=st.regs .sp := congrFun regs2 .sp
  have sp3 : (gcEnter3 st).regs .sp=st.regs .sp-2 := by
    change (gcEnter2 st).regs .sp-2=st.regs .sp-2
    rw [sp2]
  have s0 := step_runtime_loaded loaded 304 entry (by decide) gc_window_cmp
  have s1 := step_runtime_loaded code1 306 ip1 (by decide) gc_window_jb
  have s2 := step_runtime_loaded code2 308 ip2 (by decide) gc_window_push_cdr
  have s3 := step_runtime_loaded code3 310 ip3 (by decide) gc_window_car
  have s4 := step_runtime_loaded code4 312 ip4 (by decide) gc_window_call_car
  have runtime0 : RuntimeCore.Step st (gcEnter1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have runtime1 : RuntimeCore.Step (gcEnter1 st) (gcEnter2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have runtime2 : RuntimeCore.Step (gcEnter2 st) (gcEnter3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have runtime3 : RuntimeCore.Step (gcEnter3 st) (gcEnter4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s3 false⟩
  have runtime4 : RuntimeCore.Step (gcEnter4 st) (gcEnter5 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s4 false⟩
  have outside0 : OutsideInterpreterWriteFrame st (gcEnter1 st) := by
    intro point outside
    rfl
  have outside1 : OutsideInterpreterWriteFrame (gcEnter1 st) (gcEnter2 st) := by
    intro point outside
    rw [gcEnter2_not_taken test]
    rfl
  have outside2 : OutsideInterpreterWriteFrame (gcEnter2 st) (gcEnter3 st) :=
    gc_enter_push_actual_outside stack2
  have outside3 : OutsideInterpreterWriteFrame (gcEnter3 st) (gcEnter4 st) := by
    intro point outside
    rfl
  have outside4 : OutsideInterpreterWriteFrame (gcEnter4 st) (gcEnter5 st) :=
    gc_enter_call_actual_outside stack4
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((gcEnter1 st).regs .sp).toNat := by
    rw [sp1]
    exact active0
  have active2 : ¬ceiling<((gcEnter2 st).regs .sp).toNat := by
    rw [sp2]
    exact active0
  have active3 : ¬ceiling<((gcEnter3 st).regs .sp).toNat := by
    rw [sp3,spNat]
    omega
  have active4 : ¬ceiling<((gcEnter4 st).regs .sp).toNat := by
    rw [sp4,spNat]
    omega
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat) 5 st (gcEnter5 st) world world [] :=
    .cpu active0 runtime0 outside0
      (.cpu active1 runtime1 outside1
        (.cpu active2 runtime2 outside2
          (.cpu active3 runtime3 outside3
            (.cpu active4 runtime4 outside4 (.zero _ _)))))
  have runtime : RuntimeCore.Steps 5 st (gcEnter5 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.succ runtime4 (.zero _)))))
  obtain ⟨corePrefix,originalHeap,originalCode,originalIp,originalCar,originalSp⟩ :=
    gc_enter_stack_prefix heap loaded entry resources source inSource newCell root dx
  exact ⟨actualPrefix,corePrefix.trace,runtime,stage5,code5,ip5,car4,originalSp⟩

end SectorLisp.X86.FirmwareAdmittedGcCarDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCarDraft.gc_enter_push_actual_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGcCarDraft.gc_enter_call_actual_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGcCarDraft.admitted_gc_enter_car_five_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcCdrDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY_UNCOMPILED. The actual cdr continuation writes two stack words.
   Each outside frame is relative to that edge's actual current RAM. -/
private theorem add_sub_two (word : Word) : word+2-2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have two : (2 : Word).toNat=2 := by decide
  simp only [BitVec.toNat_add,BitVec.toNat_sub,two]
  omega

/-- POP315/PUSH316/CALL317 form three actual admitted CPU edges to GC304.
The original resources justify both stack layouts and the temporary POP peak.
The actual saved cdr/car and return320 slots are derived, not supplied results. -/
theorem admitted_gc_cdr_three_cpu_prefix {Protected : Address → Prop}
    {st : State} {h : Heap} {mark base next ceiling : Nat} (world : BiosWorld)
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip=315) (resources : GcCdrResources st)
    (bounded : (st.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (gcCdr3 st) world world [] ∧
    Steps 3 st (gcCdr3 st) ∧ RuntimeCore.Steps 3 st (gcCdr3 st) ∧
    StagedHeap (gcCdr3 st) h mark base next ∧ RuntimeCodeLoaded (gcCdr3 st) ∧
    (gcCdr3 st).ip=304 ∧ (gcCdr3 st).regs .sp=st.regs .sp-BitVec.ofNat 16 2 ∧
    (gcCdr3 st).regs .di=loadWord st .ss (st.regs .sp) ∧
    loadWord (gcCdr3 st) .ss ((gcCdr3 st).regs .sp)=320 ∧
    loadWord (gcCdr3 st) .ss (st.regs .sp)=st.regs .ax := by
  have ip1 : (gcCdr1 st).ip=316 := by
    change st.ip+1=316
    rw [entry]
    rfl
  have ip2 : (gcCdr2 st).ip=317 := by
    change (gcCdr1 st).ip+1=317
    rw [ip1]
    rfl
  have sp1 : (gcCdr1 st).regs .sp=st.regs .sp+2 := rfl
  have sp2 : (gcCdr2 st).regs .sp=st.regs .sp := by
    change st.regs .sp+2-2=st.regs .sp
    exact add_sub_two _
  have slot1 : (gcCdr1 st).regs .sp-2=st.regs .sp := by
    rw [sp1]
    exact add_sub_two _
  have layout1 : StackWordLayout (gcCdr1 st) ((gcCdr1 st).regs .sp-2) := by
    rw [slot1]
    exact ⟨resources.cs,resources.ss,by have lower := resources.lower; omega,
      by have upper := resources.upper; omega⟩
  have layout2 : StackWordLayout (gcCdr2 st) ((gcCdr2 st).regs .sp-2) := by
    rw [sp2]
    have original : StackWordLayout st (st.regs .sp-2) :=
      stack_decrement_layout resources.cs resources.ss 2 resources.lower
        (by have upper := resources.upper; omega)
    exact ⟨original.cs,original.ss,original.lower,original.upper⟩
  have code1 : RuntimeCodeLoaded (gcCdr1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcCdr2 st) := push_runtime_loaded code1 layout1 (.reg .ax) 1
  have popWindow : decode ((List.range 6).map (fun i => binaryByte (315+i)))=
      some (.pop .di,1) := by decide
  have pushWindow : decode ((List.range 6).map (fun i => binaryByte (316+i)))=
      some (.push (.reg .ax),1) := by decide
  have callWindow : decode ((List.range 6).map (fun i => binaryByte (317+i)))=
      some (.callRelative (BitVec.ofNat 16 0xfff0),3) := by decide
  have s0 := step_runtime_loaded loaded 315 entry (by decide) popWindow
  have s1 := step_runtime_loaded code1 316 ip1 (by decide) pushWindow
  have s2 := step_runtime_loaded code2 317 ip2 (by decide) callWindow
  have outside0 : OutsideInterpreterWriteFrame st (gcCdr1 st) := by
    intro point outside
    rfl
  have outside1 : OutsideInterpreterWriteFrame (gcCdr1 st) (gcCdr2 st) := by
    intro point outside
    change write16 st.memory (physical (st.segments .ss) (st.regs .sp+2-2))
      (st.regs .ax) point=st.memory point
    rw [add_sub_two,resources.ss]
    exact boot_word_frame st.memory (st.regs .sp) (st.regs .ax)
      (by have upper := resources.upper; omega) point outside
  have decNat : (st.regs .sp-BitVec.ofNat 16 2).toNat=(st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by have lower := resources.lower; omega)
  have outside2 : OutsideInterpreterWriteFrame (gcCdr2 st) (gcCdr3 st) := by
    intro point outside
    change write16 (gcCdr2 st).memory
      (physical ((gcCdr2 st).segments .ss) ((gcCdr2 st).regs .sp-2))
      ((gcCdr2 st).ip+BitVec.ofNat 16 3) point=(gcCdr2 st).memory point
    rw [sp2]
    change write16 (gcCdr2 st).memory (physical (st.segments .ss) (st.regs .sp-2))
      ((gcCdr2 st).ip+BitVec.ofNat 16 3) point=(gcCdr2 st).memory point
    rw [resources.ss]
    apply boot_word_frame (gcCdr2 st).memory (st.regs .sp-2) _ _ point outside
    change (st.regs .sp-BitVec.ofNat 16 2).toNat+1<65536
    rw [decNat]
    have upper := resources.upper
    omega
  have runtime0 : RuntimeCore.Step st (gcCdr1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have runtime1 : RuntimeCore.Step (gcCdr1 st) (gcCdr2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have runtime2 : RuntimeCore.Step (gcCdr2 st) (gcCdr3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have popNat : ((gcCdr1 st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [sp1]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have upper := resources.upper
    omega
  have active0 : ¬ceiling<(st.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((gcCdr1 st).regs .sp).toNat := by
    rw [popNat]
    exact Nat.not_lt_of_ge bounded
  have active2 : ¬ceiling<((gcCdr2 st).regs .sp).toNat := by
    rw [sp2]
    omega
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (gcCdr3 st) world world [] :=
    .cpu active0 runtime0 outside0 (.cpu active1 runtime1 outside1
      (.cpu active2 runtime2 outside2 (.zero _ _)))
  have runtime : RuntimeCore.Steps 3 st (gcCdr3 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.zero _)))
  obtain ⟨core,stage3,code3,ip3⟩ := gc_cdr_runtime heap loaded entry resources
  have words := gc_cdr_saved_words (st := st) entry resources
  exact ⟨actualPrefix,core,runtime,stage3,code3,ip3,gc_cdr_regs st .sp,gc_cdr_regs st .di,
    words.1,words.2⟩

end SectorLisp.X86.FirmwareAdmittedGcCdrDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCdrDraft.admitted_gc_cdr_three_cpu_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcConsDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY_UNCOMPILED. The two actual Cons heap stores each retain
memory outside the boot segment. No final heap/machine output is assumed. -/

/-- Actual242 first store, relative to the real post-XCHG state. -/
theorem cons_first_actual_store_outside {st : State} (layout : ConsLayout st) :
    OutsideInterpreterWriteFrame (cons1 st) (cons2 st) := by
  intro point outside
  rw [cons2_memory]
  change write16 st.memory (physical (st.segments .ds) (st.regs .cx))
    (st.regs .di) point=st.memory point
  rw [layout.ds]
  exact boot_word_frame st.memory (st.regs .cx) (st.regs .di)
    (by have upper := layout.heapUpper; omega) point outside

/-- Actual244 second store retains the first store's actual RAM. Its second
byte lies inside the boot segment by the original BX2/heapUpper layout. -/
theorem cons_second_actual_store_outside {st : State} (layout : ConsLayout st) :
    OutsideInterpreterWriteFrame (cons2 st) (cons3 st) := by
  have secondNat : (st.regs .bx+st.regs .cx).toNat=(st.regs .cx).toNat+2 := by
    rw [layout.bx]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have upper := layout.heapUpper
    omega
  have noWrap : (st.regs .bx+st.regs .cx).toNat+1<65536 := by
    rw [secondNat]
    have upper := layout.heapUpper
    omega
  intro point outside
  rw [cons3_memory,cons2_memory]
  unfold consFirst consSecond
  rw [layout.ds]
  exact boot_word_frame
    (write16 st.memory (physical 0x7c0 (st.regs .cx)) (st.regs .di))
    (st.regs .bx+st.regs .cx) (st.regs .ax) noWrap point outside

/-- All six fetched Cons actions form a SAME admitted parent prefix. The
RET endpoint is unrestricted; this is not a full copier or outerGC theorem.
Original ConsLayout derives code/store safety and all local SP guards. -/
theorem admitted_cons_six_cpu_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld)
    (layout : ConsLayout st) (loaded : RuntimeCodeLoaded st) (ip : st.ip=240)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      6 st (cons6 st) world world [] ∧
    Steps 6 st (cons6 st) ∧ RuntimeCore.Steps 6 st (cons6 st) ∧
    RuntimeCodeLoaded (cons6 st) ∧ (cons6 st).ip=loadWord st .ss (st.regs .sp) ∧
    (cons6 st).regs .sp=st.regs .sp+2 := by
  have space := cons_space_of_layout layout
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cons_runtime_loaded loaded space
  have ip1 : (cons1 st).ip = 242 := by x86_cons_simp; rw [ip]; rfl
  have ip2 : (cons2 st).ip = 244 := by x86_cons_simp; rw [ip]; rfl
  have ip3 : (cons3 st).ip = 246 := by x86_cons_simp; rw [ip]; rfl
  have ip4 : (cons4 st).ip = 249 := by x86_cons_simp; rw [ip]; rfl
  have ip5 : (cons5 st).ip = 250 := by x86_cons_simp; rw [ip]; rfl
  have s0 := step_runtime_loaded loaded 240 ip (by decide) cons_window_0
  have s1 := step_runtime_loaded l1 242 ip1 (by decide) cons_window_1
  have s2 := step_runtime_loaded l2 244 ip2 (by decide) cons_window_2
  have s3 := step_runtime_loaded l3 246 ip3 (by decide) cons_window_3
  have s4 := step_runtime_loaded l4 249 ip4 (by decide) cons_window_4
  have s5 := step_runtime_loaded l5 250 ip5 (by decide) cons_window_5
  have sp1 : (cons1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (cons2 st).regs .sp=st.regs .sp := rfl
  have sp3 : (cons3 st).regs .sp=st.regs .sp := rfl
  have sp4 : (cons4 st).regs .sp=st.regs .sp := rfl
  have sp5 : (cons5 st).regs .sp=st.regs .sp := rfl
  have runtime0 : RuntimeCore.Step st (cons1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have outside0 : OutsideInterpreterWriteFrame st (cons1 st) := by
    intro point outside
    rfl
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have runtime1 : RuntimeCore.Step (cons1 st) (cons2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have outside1 : OutsideInterpreterWriteFrame (cons1 st) (cons2 st) := cons_first_actual_store_outside layout
  have active1 : ¬ceiling<((cons1 st).regs .sp).toNat := by
    rw [sp1]
    exact Nat.not_lt_of_ge bounded
  have runtime2 : RuntimeCore.Step (cons2 st) (cons3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have outside2 : OutsideInterpreterWriteFrame (cons2 st) (cons3 st) := cons_second_actual_store_outside layout
  have active2 : ¬ceiling<((cons2 st).regs .sp).toNat := by
    rw [sp2]
    exact Nat.not_lt_of_ge bounded
  have runtime3 : RuntimeCore.Step (cons3 st) (cons4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s3 false⟩
  have outside3 : OutsideInterpreterWriteFrame (cons3 st) (cons4 st) := by
    intro point outside
    rfl
  have active3 : ¬ceiling<((cons3 st).regs .sp).toNat := by
    rw [sp3]
    exact Nat.not_lt_of_ge bounded
  have runtime4 : RuntimeCore.Step (cons4 st) (cons5 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s4 false⟩
  have outside4 : OutsideInterpreterWriteFrame (cons4 st) (cons5 st) := by
    intro point outside
    rfl
  have active4 : ¬ceiling<((cons4 st).regs .sp).toNat := by
    rw [sp4]
    exact Nat.not_lt_of_ge bounded
  have runtime5 : RuntimeCore.Step (cons5 st) (cons6 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s5 false⟩
  have outside5 : OutsideInterpreterWriteFrame (cons5 st) (cons6 st) := by
    intro point outside
    rfl
  have active5 : ¬ceiling<((cons5 st).regs .sp).toNat := by
    rw [sp5]
    exact Nat.not_lt_of_ge bounded
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      6 st (cons6 st) world world [] :=
    (.cpu active0 runtime0 outside0 (.cpu active1 runtime1 outside1 (.cpu active2 runtime2 outside2 (.cpu active3 runtime3 outside3 (.cpu active4 runtime4 outside4 (.cpu active5 runtime5 outside5 (.zero _ _)))))))
  have runtime : RuntimeCore.Steps 6 st (cons6 st) :=
    (.succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.succ runtime4 (.succ runtime5 (.zero _)))))))
  exact ⟨actualPrefix,cons_runtime_steps loaded ip space,runtime,l6,cons_return space,
    cons6_regs st .sp⟩

end SectorLisp.X86.FirmwareAdmittedGcConsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcConsDraft.cons_first_actual_store_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGcConsDraft.cons_second_actual_store_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGcConsDraft.admitted_cons_six_cpu_prefix

namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY_UNCOMPILED. Two nonstopping prefixes can be composed without
   inventing an endpoint halt; original guards and admitted calls are kept. -/

/-- Append the actual dispatch prefix and actual call-setup prefix at the
same parent halt. This retains both event lists, worlds and step counts. -/
theorem AdmittedBiosPrefix.append_prefix {Protected : Address → Prop} {halt : State → Prop}
    {n m : Nat} {before middle out : State} {world next after : BiosWorld}
    {firstEvents secondEvents : List BiosEvent}
    (first : AdmittedBiosPrefix Protected halt n before middle world next firstEvents)
    (second : AdmittedBiosPrefix Protected halt m middle out next after secondEvents) :
    AdmittedBiosPrefix Protected halt (n+m) before out world after (firstEvents++secondEvents) := by
  induction first with
  | zero before world => simpa only [Nat.zero_add,List.nil_append] using second
  | cpu active step frame tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      AdmittedBiosPrefix.cpu active step frame (ih second)
  | service active call tail ih =>
    simpa only [Nat.add_assoc,List.cons_append] using
      AdmittedBiosPrefix.service active call (ih second)

end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.AdmittedBiosPrefix.append_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcFinishDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft
open FirmwareAdmittedGcConsDraft

/- SOURCE_ONLY_UNCOMPILED. This integrates the six actual Cons edges into
fresh-copy finish320. It does not assume a completed copier or its output. -/

private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero before => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

/-- Actual SUB324/ADD326/RET328 have readonly RAM and original SP guards.
The final RET endpoint is deliberately unrestricted for parent composition. -/
theorem admitted_gc_adjust_three_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=324)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (gcAdjust3 st) world world [] ∧
    Steps 3 st (gcAdjust3 st) ∧ RuntimeCore.Steps 3 st (gcAdjust3 st) ∧
    RuntimeCodeLoaded (gcAdjust3 st) := by
  have ip1 : (gcAdjust1 st).ip=326 := by
    change st.ip+2=326
    rw [entry]
    rfl
  have ip2 : (gcAdjust2 st).ip=328 := by
    change (gcAdjust1 st).ip+2=328
    rw [ip1]
    rfl
  have code1 : RuntimeCodeLoaded (gcAdjust1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcAdjust2 st) := code1
  have code3 : RuntimeCodeLoaded (gcAdjust3 st) := code2
  have first := step_runtime_loaded loaded 324 entry (by decide) gc_window_sub
  have second := step_runtime_loaded code1 326 ip1 (by decide) gc_window_add
  have third := step_runtime_loaded code2 328 ip2 (by decide) gc_window_ret
  have runtime1 : RuntimeCore.Step st (gcAdjust1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices first false⟩
  have runtime2 : RuntimeCore.Step (gcAdjust1 st) (gcAdjust2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices second false⟩
  have runtime3 : RuntimeCore.Step (gcAdjust2 st) (gcAdjust3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices third false⟩
  have outside1 : OutsideInterpreterWriteFrame st (gcAdjust1 st) := by
    intro point outside
    rfl
  have outside2 : OutsideInterpreterWriteFrame (gcAdjust1 st) (gcAdjust2 st) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (gcAdjust2 st) (gcAdjust3 st) := by
    intro point outside
    rfl
  have sp1 : (gcAdjust1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcAdjust2 st).regs .sp=st.regs .sp := rfl
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((gcAdjust1 st).regs .sp).toNat := by
    rw [sp1]
    exact Nat.not_lt_of_ge bounded
  have active2 : ¬ceiling<((gcAdjust2 st).regs .sp).toNat := by
    rw [sp2]
    exact Nat.not_lt_of_ge bounded
  exact ⟨.cpu active0 runtime1 outside1 (.cpu active1 runtime2 outside2
      (.cpu active2 runtime3 outside3 (.zero _ _))),
    gc_adjust_runtime_steps loaded entry,
    .succ runtime1 (.succ runtime2 (.succ runtime3 (.zero _))),code3⟩

/-- Fresh-copy POP320/CALL321, two actual Cons heap stores and both actual
returns form an eleven-edge SAME admitted prefix. The old staged heap and
original resources derive every layout; no heap result/frame/run is supplied. -/
theorem admitted_gc_finish_eleven_prefix {Protected : Address → Prop}
    {st : State} {h : Heap} {mark base next ceiling : Nat} (world : BiosWorld)
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip=320) (resources : GcCdrResources st) (bx : st.regs .bx=2)
    (room : next+1<8192) (bounded : (st.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      11 st (gcFinish11 st) world world [] ∧
    Steps 11 st (gcFinish11 st) ∧ RuntimeCore.Steps 11 st (gcFinish11 st) ∧
    RuntimeCodeLoaded (gcFinish11 st) ∧ (gcFinish11 st).regs .sp=st.regs .sp+4 := by
  have ip1 : (gcFinish1 st).ip=321 := by
    change st.ip+1=321
    rw [entry]
    rfl
  have ip2 : (gcFinish2 st).ip=240 := by
    change (gcFinish1 st).ip+3+BitVec.ofNat 16 0xffac=240
    rw [ip1]
    rfl
  have stage1 : StagedHeap (gcFinish1 st) h mark base next := stagedHeap_frame heap rfl rfl rfl
  have code1 : RuntimeCodeLoaded (gcFinish1 st) := loaded
  have callSp : (gcFinish2 st).regs .sp=st.regs .sp := by
    simpa [gc_finish_entry_regs] using gc_finish_entry_regs st .sp
  have slot : (gcFinish1 st).regs .sp-2=st.regs .sp := callSp
  have stack1 : StackWordLayout (gcFinish1 st) ((gcFinish1 st).regs .sp-2) := by
    rw [slot]
    exact ⟨resources.cs,resources.ss,by have lower := resources.lower; omega,
      by have upper := resources.upper; omega⟩
  have stage2 : StagedHeap (gcFinish2 st) h mark base next :=
    call_stagedHeap stage1 stack1 (BitVec.ofNat 16 0xffac) 3
  have code2 : RuntimeCodeLoaded (gcFinish2 st) :=
    call_runtime_loaded code1 stack1 (BitVec.ofNat 16 0xffac) 3
  have layout : ConsLayout (gcFinish2 st) := by
    apply stagedHeap_cons_layout stage2 room
    · exact resources.cs
    · exact resources.ss
    · simpa [gc_finish_entry_regs] using bx
    · simpa [gc_finish_entry_regs] using
        (show 512≤(st.regs .sp).toNat from by have lower := resources.lower; omega)
    · simpa [gc_finish_entry_regs] using
        (show (st.regs .sp).toNat+1<32768 from by have upper := resources.upper; omega)
  have space := cons_space_of_layout layout
  -- Private window names are reconstructed as closed actual decode equations.
  have popWindow : decode ((List.range 6).map (fun i => binaryByte (320+i)))=some (.pop .di,1) := by decide
  have callWindow : decode ((List.range 6).map (fun i => binaryByte (321+i)))=
      some (.callRelative (BitVec.ofNat 16 0xffac),3) := by decide
  have popStep := step_runtime_loaded loaded 320 entry (by decide) popWindow
  have callStep := step_runtime_loaded code1 321 ip1 (by decide) callWindow
  have runtime1 : RuntimeCore.Step st (gcFinish1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices popStep false⟩
  have runtime2 : RuntimeCore.Step (gcFinish1 st) (gcFinish2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices callStep false⟩
  have outside1 : OutsideInterpreterWriteFrame st (gcFinish1 st) := by
    intro point outside
    rfl
  have outside2 : OutsideInterpreterWriteFrame (gcFinish1 st) (gcFinish2 st) := by
    intro point outside
    rw [gc_finish_call_memory st entry]
    change write16 st.memory (physical (st.segments .ss) (st.regs .sp)) 324 point=st.memory point
    rw [resources.ss]
    exact boot_word_frame st.memory (st.regs .sp) 324
      (by have upper := resources.upper; omega) point outside
  have popSp : (gcFinish1 st).regs .sp=st.regs .sp+2 := rfl
  have popNat : ((gcFinish1 st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [popSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have upper := resources.upper
    omega
  have active0 : ¬ceiling<(st.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((gcFinish1 st).regs .sp).toNat := by rw [popNat]; omega
  have phasePrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 st (gcFinish2 st) world world [] :=
    .cpu active0 runtime1 outside1 (.cpu active1 runtime2 outside2 (.zero _ _))
  obtain ⟨consPrefix,consCore,consRuntime,code8,consReturn,consSp⟩ :=
    admitted_cons_six_cpu_prefix (Protected := Protected) (ceiling := ceiling) world layout code2 ip2
      (by rw [callSp]; omega)
  have callword : loadWord (gcFinish2 st) .ss ((gcFinish2 st).regs .sp)=324 := by
    unfold loadWord
    rw [gc_finish_call_memory st entry,callSp]
    change read16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp)) 324)
      (physical (st.segments .ss) (st.regs .sp))=324
    rw [write16_at]
  have ip8 : (gcFinish8 st).ip=324 := consReturn.trans callword
  have sp8 : (gcFinish8 st).regs .sp=st.regs .sp+2 := by
    change (cons6 (gcFinish2 st)).regs .sp=st.regs .sp+2
    rw [consSp,callSp]
  have nat8 : ((gcFinish8 st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [sp8]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have upper := resources.upper
    omega
  obtain ⟨adjustPrefix,adjustCore,adjustRuntime,code11⟩ :=
    admitted_gc_adjust_three_prefix (Protected := Protected) (ceiling := ceiling) world code8 ip8
      (by
        change ((gcFinish8 st).regs .sp).toNat≤ceiling
        rw [nat8]
        exact bounded)
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      11 st (gcFinish11 st) world world [] := by
    simpa only [List.nil_append,gcFinish11,gcFinish8] using
      AdmittedBiosPrefix.append_prefix (AdmittedBiosPrefix.append_prefix phasePrefix consPrefix) adjustPrefix
  have phaseCore : Steps 2 st (gcFinish2 st) := .succ popStep (.succ callStep (.zero _))
  have phaseRuntime : RuntimeCore.Steps 2 st (gcFinish2 st) := .succ runtime1 (.succ runtime2 (.zero _))
  exact ⟨actualPrefix,(phaseCore.append consCore).append adjustCore,
    runtime_append (runtime_append phaseRuntime consRuntime) adjustRuntime,code11,gc_finish_regs st .sp⟩

end SectorLisp.X86.FirmwareAdmittedGcFinishDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcFinishDraft.admitted_gc_adjust_three_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedGcFinishDraft.admitted_gc_finish_eleven_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcReadonlyExitDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. Actual old-pointer GC stop instructions retain
adjacent-state write frames. This is a prefix, not full GC existence. -/

/-- CMP304, taken JB306, XCHG249 and RET250 are actual fetched CPU edges.
Every input SP stays at the original value; RET may cross the parent ceiling.
No successful run, output state, or outside-write premise is supplied. -/
theorem admitted_gc_stop_four_cpu_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=304)
    (old : (st.regs .di).toNat<(st.regs .dx).toNat)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 st (gcStop4 st) world world [] ∧
    Steps 4 st (gcStop4 st) ∧ RuntimeCore.Steps 4 st (gcStop4 st) ∧
    (gcStop4 st).memory=st.memory ∧ (gcStop4 st).regs .sp=st.regs .sp+2 := by
  have core : SectorLisp.X86.Steps 4 st (gcStop4 st) :=
    gc_stop_runtime_steps (st := st) loaded entry old
  have taken := gcStop2_taken old
  have ip1 : (gcStop1 st).ip = 306 := by change st.ip + 2 = 306; rw [entry]; rfl
  have ip2 : (gcStop2 st).ip = 249 := by
    rw [taken]
    change (gcStop1 st).ip + 2 + signedByte 0xc5 = 249
    rw [ip1]
    rfl
  have ip3 : (gcStop3 st).ip = 250 := by
    change (gcStop2 st).ip + 1 = 250
    rw [ip2]
    rfl
  have l1 : RuntimeCodeLoaded (gcStop1 st) := loaded
  have l2 : RuntimeCodeLoaded (gcStop2 st) := by
    rw [taken]
    exact runtimeCode_setIp l1 _
  have l3 : RuntimeCodeLoaded (gcStop3 st) := by
    simpa only [RuntimeCodeLoaded, gcStop3, execute, setReg, setIp] using l2
  have s0 := step_runtime_loaded loaded 304 entry (by decide) gc_window_cmp
  have s1 := step_runtime_loaded l1 306 ip1 (by decide) gc_window_jb
  have s2 := step_runtime_loaded l2 249 ip2 (by decide) cons_window_4
  have s3 := step_runtime_loaded l3 250 ip3 (by decide) cons_window_5
  have sp1 : (gcStop1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcStop2 st).regs .sp=st.regs .sp := by rw [taken]; rfl
  have sp3 : (gcStop3 st).regs .sp=st.regs .sp := by
    change (gcStop2 st).regs .sp=st.regs .sp
    exact sp2
  have outside0 : OutsideInterpreterWriteFrame st (gcStop1 st) := by
    intro point outside
    rfl
  have outside1 : OutsideInterpreterWriteFrame (gcStop1 st) (gcStop2 st) := by
    rw [taken]
    intro point outside
    rfl
  have outside2 : OutsideInterpreterWriteFrame (gcStop2 st) (gcStop3 st) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (gcStop3 st) (gcStop4 st) := by
    intro point outside
    rfl
  have runtime0 : RuntimeCore.Step st (gcStop1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have runtime1 : RuntimeCore.Step (gcStop1 st) (gcStop2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have runtime2 : RuntimeCore.Step (gcStop2 st) (gcStop3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have runtime3 : RuntimeCore.Step (gcStop3 st) (gcStop4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s3 false⟩
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((gcStop1 st).regs .sp).toNat := by
    rw [sp1]
    exact Nat.not_lt_of_ge bounded
  have active2 : ¬ceiling<((gcStop2 st).regs .sp).toNat := by
    rw [sp2]
    exact Nat.not_lt_of_ge bounded
  have active3 : ¬ceiling<((gcStop3 st).regs .sp).toNat := by
    rw [sp3]
    exact Nat.not_lt_of_ge bounded
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat) 4 st (gcStop4 st) world world [] :=
    .cpu active0 runtime0 outside0 (.cpu active1 runtime1 outside1
      (.cpu active2 runtime2 outside2 (.cpu active3 runtime3 outside3 (.zero _ _))))
  have runtime : RuntimeCore.Steps 4 st (gcStop4 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.zero _))))
  have memory : (gcStop4 st).memory=st.memory :=
    gc_stop_memory (st := st) old
  have stack : (gcStop4 st).regs .sp=st.regs .sp+2 := by
    change (gcStop3 st).regs .sp+2=st.regs .sp+2
    rw [sp3]
  refine And.intro actualPrefix ?_
  refine And.intro core ?_
  refine And.intro runtime ?_
  exact And.intro memory stack

end SectorLisp.X86.FirmwareAdmittedGcReadonlyExitDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcReadonlyExitDraft.admitted_gc_stop_four_cpu_prefix

namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY_UNCOMPILED. Raise a parent SP ceiling on the same admitted
prefix, preserving each actual CPU frame and firmware admission. -/

/-- A higher parent ceiling cannot stop before the lower child ceiling.
Only prefix guards change; count, machines, worlds, events and admitted
service calls are exactly the original witnesses. -/
theorem AdmittedBiosPrefix.weaken_stack_ceiling {Protected : Address → Prop}
    {childCeiling parentCeiling count : Nat} {before out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (prefixRun : AdmittedBiosPrefix Protected
      (fun state => childCeiling<(state.regs .sp).toNat) count before out world after events)
    (bounded : childCeiling≤parentCeiling) :
    AdmittedBiosPrefix Protected
      (fun state => parentCeiling<(state.regs .sp).toNat) count before out world after events := by
  induction prefixRun with
  | zero st world => exact .zero st world
  | cpu active step frame tail ih =>
    exact .cpu (by change ¬parentCeiling<_; change ¬childCeiling<_ at active; omega) step frame ih
  | service active call tail ih =>
    exact .service (by change ¬parentCeiling<_; change ¬childCeiling<_ at active; omega) call ih

end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.AdmittedBiosPrefix.weaken_stack_ceiling

namespace SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedGcCarDraft FirmwareAdmittedGcCdrDraft FirmwareAdmittedGcFinishDraft
open FirmwareAdmittedGcReadonlyExitDraft

/- SOURCE_ONLY_UNCOMPILED. Complete fuel induction retains the original
GcPost, exact budget and stack-prefix proof. SAME admitted CPU prefixes are
constructed from actual local instruction frames, never from raw erasure. -/

private theorem word_two : (2 : Word)=BitVec.ofNat 16 2 := by decide
private theorem word_four : (4 : Word)=BitVec.ofNat 16 4 := by decide

private theorem old_copy_stack_prefix {st : State} {h : Heap} {mark base next : Nat} {p : Ptr}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st) (entry : st.ip=304)
    (bound : PtrInHeap base p) (old : OldPtr mark p)
    (root : st.regs .di=encodePtr p) (dx : st.regs .dx=encodeCell mark) :
    CoreStackPrefix (st.regs .sp).toNat 4 st (gcStop4 st) := by
  have capacity : base<8192 := by have h := heap.lower; have c := heap.capacity; omega
  have test : (st.regs .di).toNat<(st.regs .dx).toNat := by
    rw [root,dx]
    exact (gc_unsigned_test capacity heap.order bound).2 old
  exact gc_stop_stack_prefix loaded entry test

private theorem old_copy_admitted_prefix {Protected : Address → Prop}
    {st : State} {h : Heap} {mark base next : Nat} {p : Ptr} (world : BiosWorld)
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st) (entry : st.ip=304)
    (bound : PtrInHeap base p) (old : OldPtr mark p)
    (root : st.regs .di=encodePtr p) (dx : st.regs .dx=encodeCell mark) :
    AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
      4 st (gcStop4 st) world world [] := by
  have capacity : base<8192 := by have h := heap.lower; have c := heap.capacity; omega
  have test : (st.regs .di).toNat<(st.regs .dx).toNat := by
    rw [root,dx]
    exact (gc_unsigned_test capacity heap.order bound).2 old
  exact (admitted_gc_stop_four_cpu_prefix world loaded entry test (Nat.le_refl _)).1

theorem gc_machine_copy_admitted_stack_budget {Protected : Address → Prop}
    (world : BiosWorld) {src : Heap} {mark base fuel : Nat}
    (sourceChildren : ∀ a u v, src a = some (u,v) → PtrInHeap base u ∧ PtrInHeap base v)
    (closed : OldClosed src mark)
    {h : Heap} {next : Nat} {p : Ptr} {r : CopyResult}
    (copyRun : copy src mark fuel h next p = some r)
    (agree : OldAgree src h base)
    {st : State} (heap : StagedHeap st h mark base next)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (env : GcEnvironment st mark base)
    (root : st.regs .di = encodePtr p) (bound : PtrInHeap base p)
    (stack : 512 + 4 * fuel ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 1 < 32768)
    (capacity : r.next < 8192) :
    ∃ out steps, GcPost st out mark base next fuel r steps ∧ steps = 4+23*(r.next-next) ∧
      CoreStackPrefix (st.regs .sp).toNat steps st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
        steps st out world world [] := by
  induction fuel generalizing h next p r st with
  | zero => simp [copy] at copyRun
  | succ fuel ih =>
    cases p with
    | atom symbol =>
      simp only [copy, Option.some.injEq] at copyRun
      cases copyRun
      exact ⟨gcStop4 st, 4, gc_old_runtime_post heap loaded entry bound trivial root env.dx,by simp,
        old_copy_stack_prefix heap loaded entry bound trivial root env.dx,
        old_copy_admitted_prefix world heap loaded entry bound trivial root env.dx⟩
    | cell a =>
      by_cases old : a < mark
      · simp only [copy, if_pos old, Option.some.injEq] at copyRun
        cases copyRun
        exact ⟨gcStop4 st, 4, gc_old_runtime_post heap loaded entry bound old root env.dx,by simp,
        old_copy_stack_prefix heap loaded entry bound old root env.dx,
        old_copy_admitted_prefix world heap loaded entry bound old root env.dx⟩
      · cases source : src a with
        | none => simp [copy, old, source] at copyRun
        | some pair =>
          rcases pair with ⟨car,cdr⟩
          cases carRun : copy src mark fuel h next car with
          | none => simp [copy, old, source, carRun] at copyRun
          | some rp =>
            cases cdrRun : copy src mark fuel rp.heap rp.next cdr with
            | none => simp [copy, old, source, carRun, cdrRun] at copyRun
            | some rq =>
              by_cases fresh : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg old, source, carRun, cdrRun, if_pos fresh,
                  Option.some.injEq] at copyRun
                cases copyRun
                have baseBound : base < 8192 := by have := heap.lower; have := heap.capacity; omega
                have inSource : a < base := bound
                have newCell : mark ≤ a := by omega
                have cell : h a = some (car,cdr) := by rw [agree a inSource]; exact source
                have children := sourceChildren a car cdr source
                have test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat := by
                  rw [root, env.dx]
                  intro less
                  have retained := (gc_unsigned_test baseBound heap.order bound).1 less
                  change a < mark at retained
                  omega
                have resources : GcFrameResources st :=
                  ⟨env.cs, env.ss, env.bx, by omega, stackUpper⟩
                obtain ⟨enterSteps, enterHeap, enterCode, enterIp, enterCar, enterSp⟩ :=
                  gc_enter_stack_prefix heap loaded entry resources cell inSource newCell root env.dx
                obtain ⟨enterAdmitted,_,_,_,_,_,_,_⟩ :=
                  admitted_gc_enter_car_five_prefix (ceiling := (st.regs .sp).toNat) world
                    heap loaded entry resources cell inSource newCell root env.dx (Nat.le_refl _)
                let child := gcEnter5 st
                have envChild : GcEnvironment child mark base := env.afterEnter test
                have childSp : child.regs .sp = st.regs .sp - BitVec.ofNat 16 4 := by
                  simpa only [word_four] using enterSp
                have childNat : (child.regs .sp).toNat = (st.regs .sp).toNat - 4 := by
                  rw [childSp, word_decrement_toNat (st.regs .sp) 4 (by omega)]
                have carLower := C.copy_next_mono carRun
                have cdrLower := C.copy_next_mono cdrRun
                obtain ⟨afterCar, carSteps, carPost, carCost, carPrefix,carAdmitted⟩ := ih carRun agree enterHeap enterCode enterIp
                  envChild enterCar children.1 (by rw [childNat]; omega)
                  (by rw [childNat]; omega) (by change rq.next+1 < 8192 at capacity; omega)
                have envCar := envChild.afterPost carPost
                have carSp : afterCar.regs .sp = st.regs .sp - BitVec.ofNat 16 2 := by
                  rw [carPost.sp, childSp, word_two]
                  exact gc_child_return_sp (by omega) stackUpper
                have carNat : (afterCar.regs .sp).toNat = (st.regs .sp).toNat - 2 := by
                  rw [carSp, word_decrement_toNat (st.regs .sp) 2 (by omega)]
                have carResources : GcCdrResources afterCar :=
                  ⟨envCar.cs, envCar.ss, by rw [carNat]; omega, by rw [carNat]; omega⟩
                obtain ⟨childReturn, savedCdr, parentReturn⟩ :=
                  gc_enter_saved_words heap entry resources cell inSource newCell root env.dx
                have carIp : afterCar.ip = 315 := carPost.returned.trans childReturn
                have cdrWord : loadWord afterCar .ss (afterCar.regs .sp) = encodePtr cdr := by
                  rw [carSp, gc_post_caller_word carPost envChild.ss
                    (offset := st.regs .sp - BitVec.ofNat 16 2)
                    (by rw [childNat, word_decrement_toNat (st.regs .sp) 2 (by omega)]; omega)
                    (by rw [word_decrement_toNat (st.regs .sp) 2 (by omega)]; omega)]
                  simpa only [word_two] using savedCdr
                have parentCarWord : loadWord afterCar .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) :=
                  (gc_post_caller_word carPost envChild.ss (offset := st.regs .sp)
                    (by rw [childNat]; omega) stackUpper).trans parentReturn
                obtain ⟨continueSteps, continueHeap, continueCode, continueIp⟩ :=
                  gc_cdr_stack_prefix carPost.heap carPost.code carIp carResources
                obtain ⟨continueAdmitted,_,_,_,_,_,_,_,_,_⟩ :=
                  admitted_gc_cdr_three_cpu_prefix (ceiling := (st.regs .sp).toNat) world
                    carPost.heap carPost.code carIp carResources (by rw [carNat]; omega)
                let childCdr := gcCdr3 afterCar
                have envCdr : GcEnvironment childCdr mark base := envCar.afterCdr
                have cdrInput : childCdr.regs .di = encodePtr cdr := (gc_cdr_regs afterCar .di).trans cdrWord
                have cdrSp : childCdr.regs .sp = st.regs .sp - BitVec.ofNat 16 4 := by
                  rw [gc_cdr_regs, carSp]
                  apply BitVec.eq_of_toNat_eq
                  have sBound := (st.regs .sp).isLt
                  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                have cdrNat : (childCdr.regs .sp).toNat = (st.regs .sp).toNat - 4 := by
                  rw [cdrSp, word_decrement_toNat (st.regs .sp) 4 (by omega)]
                have initialClosed : OldClosed h mark := source_closed_of_agreement heap.order closed agree
                have initialRegion := stagedHeap_regionClosed heap initialClosed
                have sourcePrefix := copy_source_prefix_frame carRun initialRegion heap.order heap.lower
                have carAgreement : OldAgree src rp.heap base := by
                  intro b oldb
                  exact (sourcePrefix b oldb).trans (agree b oldb)
                obtain ⟨afterCdr, cdrSteps, cdrPost, cdrCost, cdrPrefix,cdrAdmitted⟩ := ih cdrRun carAgreement continueHeap continueCode continueIp
                  envCdr cdrInput children.2 (by rw [cdrNat]; omega)
                  (by rw [cdrNat]; omega) (by change rq.next+1 < 8192 at capacity; omega)
                have envFinish := envCdr.afterPost cdrPost
                have finishSp : afterCdr.regs .sp = st.regs .sp - BitVec.ofNat 16 2 := by
                  rw [cdrPost.sp, cdrSp, word_two]
                  exact gc_child_return_sp (by omega) stackUpper
                have finishNat : (afterCdr.regs .sp).toNat = (st.regs .sp).toNat - 2 := by
                  rw [finishSp, word_decrement_toNat (st.regs .sp) 2 (by omega)]
                have finishResources : GcCdrResources afterCdr :=
                  ⟨envFinish.cs, envFinish.ss, by rw [finishNat]; omega, by rw [finishNat]; omega⟩
                obtain ⟨cdrReturn, savedCar⟩ := gc_cdr_saved_words carIp carResources
                have finishIp : afterCdr.ip = 320 := cdrPost.returned.trans cdrReturn
                have finishCar : loadWord afterCdr .ss (afterCdr.regs .sp) = encodeGcPtr mark base rp.root := by
                  have same : afterCdr.regs .sp = afterCar.regs .sp := finishSp.trans carSp.symm
                  rw [same, gc_post_caller_word cdrPost envCdr.ss (offset := afterCar.regs .sp)
                    (by rw [cdrNat, carNat]; omega) (by rw [carNat]; omega)]
                  exact savedCar.trans carPost.root
                have room : rq.next + 1 < 8192 := capacity
                have layout := gc_finish_cons_layout cdrPost.heap finishResources envFinish.bx room
                obtain ⟨finishSteps, finishHeap, finishCode, finishRoot⟩ :=
                  gc_finish_stack_prefix cdrPost.heap cdrPost.code finishIp finishResources envFinish.bx room
                    finishCar cdrPost.root (ptrInHeap_mono cdrLower carPost.rootBound) cdrPost.rootBound
                    (C.allowed_mono cdrLower carPost.rootAllowed) cdrPost.rootAllowed envFinish.si envFinish.dx
                obtain ⟨finishAdmitted,_,_,_,_⟩ :=
                  admitted_gc_finish_eleven_prefix (ceiling := (st.regs .sp).toNat) world
                    cdrPost.heap cdrPost.code finishIp finishResources envFinish.bx room
                    (by rw [finishNat]; omega)
                have parentCdrWord : loadWord childCdr .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) :=
                  (gc_cdr_caller_word carIp carResources (offset := st.regs .sp)
                    (by rw [carNat]; omega) stackUpper).trans parentCarWord
                have parentFinishWord : loadWord afterCdr .ss (st.regs .sp) = loadWord st .ss (st.regs .sp) :=
                  (gc_post_caller_word cdrPost envCdr.ss (offset := st.regs .sp)
                    (by rw [cdrNat]; omega) stackUpper).trans parentCdrWord
                have finishReturnOffset : afterCdr.regs .sp + BitVec.ofNat 16 2 = st.regs .sp := by
                  rw [finishSp]
                  apply BitVec.eq_of_toNat_eq
                  have sBound := (st.regs .sp).isLt
                  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                  omega
                let out := gcFinish11 afterCdr
                refine ⟨out, ((5+carSteps)+3+cdrSteps)+11, ?_, ?_, ?_, ?_⟩
                · refine ⟨(((enterSteps.trace.append carPost.trace).append continueSteps.trace).append cdrPost.trace).append finishSteps.trace,
                    ?_, finishHeap, finishCode, finishRoot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · change next ≤ rq.next + 1
                    omega
                  · change rq.next < rq.next + 1
                    omega
                  · change rq.next < mark ∨ (base ≤ rq.next ∧ rq.next < rq.next+1)
                    exact Or.inr ⟨by have := heap.lower; omega, by omega⟩
                  · rw [gc_finish_regs, finishSp, word_two, word_four]
                    apply BitVec.eq_of_toNat_eq
                    have sBound := (st.regs .sp).isLt
                    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                    omega
                  · have returned := gc_finish_return finishIp finishResources layout
                    rw [finishReturnOffset] at returned
                    exact returned.trans parentFinishWord
                  · intro reg ax di sp cx
                    have inCdr := cdrPost.registers reg ax di sp cx
                    have inCar := carPost.registers reg ax di sp cx
                    have inEnter := gc_enter_reg_frame test reg di sp
                    have finishFrame : out.regs reg = afterCdr.regs reg := by
                      change (gcFinish11 afterCdr).regs reg = afterCdr.regs reg
                      cases reg <;> simp only [gc_finish_regs] <;> contradiction
                    have continueFrame : childCdr.regs reg = afterCar.regs reg := by
                      change (gcCdr3 afterCar).regs reg = afterCar.regs reg
                      cases reg <;> simp only [gc_cdr_regs] <;> contradiction
                    exact finishFrame.trans (inCdr.trans (continueFrame.trans (inCar.trans inEnter)))
                  · have finishSegments : out.segments = afterCdr.segments := rfl
                    exact finishSegments.trans (cdrPost.segments.trans
                      ((gc_cdr_segments afterCar).trans (carPost.segments.trans (gc_enter_segment_frame test))))
                  · exact (gc_finish_direction afterCdr).trans (cdrPost.direction.trans
                      ((gc_cdr_direction afterCar).trans (carPost.direction.trans (gc_enter_direction test))))
                  · intro address outside
                    have finishOutside := gc_outside_finish (st := st) (finish := afterCdr)
                      (initialNext := next) (allocated := rq.next) (finalNext := rq.next+1)
                      (depth := fuel+1) (p := address)
                      (by rw [finishNat]; omega)
                      (by rw [cdrPost.heap.frontier, encodeCell_toNat cdrPost.heap.capacity])
                      (by omega) (by omega) stackUpper (by omega) (by omega) outside
                    have finishFrame := gc_finish_interval_frame finishIp finishResources layout
                      finishOutside.1 finishOutside.2
                    have cdrOutside := gc_outside_child (st := st) (child := childCdr)
                      (initialNext := next) (childInitial := rp.next) (finalNext := rq.next+1)
                      (childFinal := rq.next) (depth := fuel+1) (childDepth := fuel) (p := address)
                      (by rw [cdrNat]; omega) (by omega) (by omega) carLower (by omega) outside
                    have cdrFrame := cdrPost.outsideBytes address cdrOutside
                    have continueOutside := gc_outside_cdr (st := st) (continuation := afterCar)
                      (p := address) (by rw [carNat]; omega) (by omega) (by omega) stackUpper outside
                    have continueFrame := gc_cdr_stack_frame carIp carResources continueOutside
                    have carOutside := gc_outside_child (st := st) (child := child)
                      (initialNext := next) (childInitial := next) (finalNext := rq.next+1)
                      (childFinal := rp.next) (depth := fuel+1) (childDepth := fuel) (p := address)
                      (by rw [childNat]; omega) (by omega) (by omega) (Nat.le_refl _) (by omega) outside
                    have carFrame := carPost.outsideBytes address carOutside
                    have enterOutside := gc_outside_enter (st := st) (p := address)
                      (by omega) (by omega) stackUpper outside
                    have enterFrame := gc_enter_stack_frame heap entry resources cell inSource newCell root env.dx enterOutside
                    exact finishFrame.trans (cdrFrame.trans (continueFrame.trans (carFrame.trans enterFrame)))
                · rw [carCost,cdrCost]
                  change ((5+(4+23*(rp.next-next)))+3+(4+23*(rq.next-rp.next)))+11 =
                    4+23*(rq.next+1-next)
                  omega
                · have carCovered := carPrefix.weaken
                    (show (child.regs .sp).toNat≤(st.regs .sp).toNat from by rw [childNat]; omega)
                  have continuationCovered := continueSteps.weaken
                    (show (afterCar.regs .sp).toNat+2≤(st.regs .sp).toNat from by rw [carNat]; omega)
                  have cdrCovered := cdrPrefix.weaken
                    (show (childCdr.regs .sp).toNat≤(st.regs .sp).toNat from by rw [cdrNat]; omega)
                  have finishCovered := finishSteps.weaken
                    (show (afterCdr.regs .sp).toNat+2≤(st.regs .sp).toNat from by rw [finishNat]; omega)
                  exact (((enterSteps.append carCovered).append continuationCovered).append cdrCovered).append finishCovered
                · have carCovered := carAdmitted.weaken_stack_ceiling
                    (show (child.regs .sp).toNat≤(st.regs .sp).toNat from by rw [childNat]; omega)
                  have cdrCovered := cdrAdmitted.weaken_stack_ceiling
                    (show (childCdr.regs .sp).toNat≤(st.regs .sp).toNat from by rw [cdrNat]; omega)
                  simpa only [List.nil_append,List.append_nil] using
                    AdmittedBiosPrefix.append_prefix
                      (AdmittedBiosPrefix.append_prefix
                        (AdmittedBiosPrefix.append_prefix
                          (AdmittedBiosPrefix.append_prefix enterAdmitted carCovered) continueAdmitted)
                        cdrCovered) finishAdmitted
              · simp [copy, old, source, carRun, cdrRun, fresh] at copyRun

end SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft.gc_machine_copy_admitted_stack_budget

namespace SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY_UNCOMPILED. Original finite-value completeness supplies the
pure copy result; actual SAME admission follows from complete fuel induction. -/

theorem gc_machine_value_admitted_stack_budget {Protected : Address → Prop}
    (world : BiosWorld) {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (ordered : HeapOrdered src)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 304)
    (env : GcEnvironment st mark base)
    (root : st.regs .di = encodePtr p) (bound : PtrInHeap base p)
    (stack : 512 + 4 * (v.depth + 1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 1 < 32768)
    (capacity : base + v.cells < 8192) :
    ∃ r out steps,
      copy src mark (v.depth + 1) src base p = some r ∧
      GcPost st out mark base base (v.depth + 1) r steps ∧
      base ≤ r.next ∧ r.next ≤ base + v.cells ∧
      steps=4+23*(r.next-base) ∧ CoreStackPrefix (st.regs .sp).toNat steps st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
        steps st out world world [] := by
  have stage := initial_stagedHeap heap order
  obtain ⟨r, copied, lower, upper, fresh⟩ := copy_complete value
    (stagedHeap_freshFrom stage) order (show v.depth < v.depth+1 from by omega)
  obtain ⟨out, steps, post, cost, stackPrefix,admittedPrefix⟩ := gc_machine_copy_admitted_stack_budget world heap.children
    (heapOrdered_oldClosed ordered mark) copied (fun _ _ => rfl)
    stage loaded entry env root bound stack stackUpper (by omega)
  exact ⟨r, out, steps, copied, post, lower, upper, cost, stackPrefix,admittedPrefix⟩

/-- A represented finite value and the original resources produce the actual
recursive GC304 first return. Pure copier completion and every admitted CPU
frame are derived. Observed SAME runs are calibrated only by safe forward
erasure into the existing deterministic Core first-return theorem. -/
theorem gc_machine_value_admitted_first_sp_return {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : AdmittedCompatibleTransport Compatible Protected)
    {src : Heap} {mark base : Nat} {p : Ptr} {v : Value} {st : State} {world : BiosWorld}
    (initial : Compatible st world) (heap : MachineHeap st src base) (ordered : HeapOrdered src)
    (value : Represents src p v) (order : mark≤base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=304) (env : GcEnvironment st mark base)
    (root : st.regs .di=encodePtr p) (bound : PtrInHeap base p)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1<32768) (capacity : base+v.cells<8192) :
    ∃ r out steps,
      copy src mark (v.depth+1) src base p=some r ∧
      GcPost st out mark base base (v.depth+1) r steps ∧
      base≤r.next ∧ r.next≤base+v.cells ∧ steps=4+23*(r.next-base) ∧
      CoreStackPrefix (st.regs .sp).toNat steps st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
        steps st out world world [] ∧
      AdmittedBiosUntil Protected (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
        steps st out world world [] ∧ Compatible out world ∧
      (∀ observedCount actual after events,
        AdmittedBiosUntil Protected (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
          observedCount st actual world after events →
        observedCount=steps ∧ actual=out ∧ after=world ∧ events=[] ∧
          GcPost st actual mark base base (v.depth+1) r observedCount ∧ Compatible actual after) := by
  obtain ⟨r,out,steps,copied,post,lower,upper,cost,stackPrefix,admittedPrefix⟩ :=
    gc_machine_value_admitted_stack_budget world heap ordered value order loaded entry env root bound
      stack stackUpper capacity
  have outSp : (out.regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [post.sp]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two]
    omega
  have crossed : (st.regs .sp).toNat<(out.regs .sp).toNat := by rw [outSp]; omega
  have actualReturn : AdmittedBiosUntil Protected
      (fun state => (st.regs .sp).toNat<(state.regs .sp).toNat)
      steps st out world world [] := by
    simpa only [Nat.add_zero,List.append_nil] using
      AdmittedBiosPrefix.append_until admittedPrefix (AdmittedBiosUntil.done crossed)
  have compatible := admitted_until_compatible_new transport actualReturn initial
  obtain ⟨reference,allObserved⟩ := stackPrefix.firstSpReturn crossed world
  refine ⟨r,out,steps,copied,post,lower,upper,cost,stackPrefix,admittedPrefix,actualReturn,compatible,?_⟩
  intro observedCount actual after events observed
  obtain ⟨countSame,stateSame,worldSame,eventsSame⟩ :=
    allObserved observedCount actual after events (admitted_until_erases observed)
  cases countSame
  cases stateSame
  cases worldSame
  cases eventsSame
  exact ⟨rfl,rfl,rfl,rfl,post,compatible⟩

end SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft.gc_machine_value_admitted_stack_budget
#print axioms SectorLisp.X86.FirmwareAdmittedGcCopyBudgetDraft.gc_machine_value_admitted_first_sp_return

namespace SectorLisp.X86.FirmwareAdmittedGcCallDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY_UNCOMPILED. The actual448 prelude consumes the saved mark and
   writes return455 into the same stack slot. No frame or child result is assumed. -/

/-- Four actual fetched CPU edges reach recursive GC304 with original SP.
All four guards follow from the explicit original-SP+2 stage ceiling. -/
theorem admitted_gc_call_four_cpu_prefix {Protected : Address → Prop}
    {st : State} {h : Heap} {mark base next ceiling : Nat} (world : BiosWorld)
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip=448) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (bounded : (st.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 st (gcCall4 st) world world [] ∧
    Steps 4 st (gcCall4 st) ∧ RuntimeCore.Steps 4 st (gcCall4 st) ∧
    StagedHeap (gcCall4 st) h mark base next ∧ RuntimeCodeLoaded (gcCall4 st) ∧
    (gcCall4 st).ip=304 ∧ (gcCall4 st).regs .sp=st.regs .sp ∧
    loadWord (gcCall4 st) .ss ((gcCall4 st).regs .sp)=455 := by
  have ip1 : (gcCall1 st).ip=449 := by
    change st.ip+1=449
    rw [entry]
    rfl
  have ip2 : (gcCall2 st).ip=451 := by
    change (gcCall1 st).ip+2=451
    rw [ip1]
    rfl
  have ip3 : (gcCall3 st).ip=452 := by
    change (gcCall2 st).ip+1=452
    rw [ip2]
    rfl
  have code1 : RuntimeCodeLoaded (gcCall1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcCall2 st) := loaded
  have code3 : RuntimeCodeLoaded (gcCall3 st) := loaded
  have core0 : step st = some (gcCall1 st) :=
    step_runtime_loaded loaded 448 entry (by decide) (instruction := .pop .dx) (length := 1) (by decide)
  have core1 : step (gcCall1 st) = some (gcCall2 st) :=
    step_runtime_loaded code1 449 ip1 (by decide) (instruction := .mov (.reg .si) (.reg .cx)) (length := 2) (by decide)
  have core2 : step (gcCall2 st) = some (gcCall3 st) :=
    step_runtime_loaded code2 451 ip2 (by decide) (instruction := .xchgReg .ax .di) (length := 1) (by decide)
  have core3 : step (gcCall3 st) = some (gcCall4 st) :=
    step_runtime_loaded code3 452 ip3 (by decide) (instruction := .callRelative (BitVec.ofNat 16 0xff69)) (length := 3) (by decide)
  have outside0 : OutsideInterpreterWriteFrame st (gcCall1 st) := by
    intro point outside
    rfl
  have outside1 : OutsideInterpreterWriteFrame (gcCall1 st) (gcCall2 st) := by
    intro point outside
    rfl
  have outside2 : OutsideInterpreterWriteFrame (gcCall2 st) (gcCall3 st) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (gcCall3 st) (gcCall4 st) := by
    intro point outside
    change (gcCall4 st).memory point=st.memory point
    rw [gc_call_memory st entry,ss]
    exact boot_word_frame st.memory (st.regs .sp) 455 (by omega) point outside
  have plusNat : (st.regs .sp+2).toNat=(st.regs .sp).toNat+2 := by
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two]
    omega
  have active0 : ¬ceiling<(st.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((gcCall1 st).regs .sp).toNat := by
    change ¬ceiling<(st.regs .sp+2).toNat
    rw [plusNat]
    omega
  have active2 : ¬ceiling<((gcCall2 st).regs .sp).toNat := by
    change ¬ceiling<(st.regs .sp+2).toNat
    rw [plusNat]
    omega
  have active3 : ¬ceiling<((gcCall3 st).regs .sp).toNat := by
    change ¬ceiling<(st.regs .sp+2).toNat
    rw [plusNat]
    omega
  have runtime0 : RuntimeCore.Step st (gcCall1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices core0 false⟩
  have runtime1 : RuntimeCore.Step (gcCall1 st) (gcCall2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices core1 false⟩
  have runtime2 : RuntimeCore.Step (gcCall2 st) (gcCall3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices core2 false⟩
  have runtime3 : RuntimeCore.Step (gcCall3 st) (gcCall4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices core3 false⟩
  have prefixRun : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 st (gcCall4 st) world world [] :=
    .cpu active0 runtime0 outside0 (.cpu active1 runtime1 outside1
      (.cpu active2 runtime2 outside2 (.cpu active3 runtime3 outside3 (.zero _ _))))
  have runtime : RuntimeCore.Steps 4 st (gcCall4 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.zero _))))
  obtain ⟨core,stage4,code4,ip4⟩ := gc_call_runtime heap loaded entry cs ss lower upper
  exact ⟨prefixRun,core,runtime,stage4,code4,ip4,gc_call_regs st .sp,
    gc_call_return_word entry⟩

end SectorLisp.X86.FirmwareAdmittedGcCallDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCallDraft.admitted_gc_call_four_cpu_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcMovePrepDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

private theorem gc_move_prep_sub459_decode :
    decode ((List.range 6).map (fun i => binaryByte (459+i))) =
      some (.alu .sub (.reg .cx) (.reg .si),2) := by decide

private theorem gc_move_prep_cmp461_decode :
    decode ((List.range 6).map (fun i => binaryByte (461+i))) =
      some (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 0)),2) := by decide

/- SOURCE_ONLY_UNCOMPILED. Actual fixed byte-register instructions at455
retain every adjacent RAM frame, not just the final memory equality. -/

/-- MOV DI,DX; ADD DL,DL; SUB CX,SI; CMP AL,0 form the actual four-edge
count-preparation prefix. Original code and SP ceiling are the only machine
inputs; byte arithmetic is executed directly and does not store memory. -/
theorem admitted_gc_move_prep_four_cpu_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=455)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 st (gcMovePrep4 st) world world [] ∧
    Steps 4 st (gcMovePrep4 st) ∧ RuntimeCore.Steps 4 st (gcMovePrep4 st) ∧
    RuntimeCodeLoaded (gcMovePrep4 st) ∧ (gcMovePrep4 st).ip=463 ∧
    (gcMovePrep4 st).memory=st.memory ∧ (gcMovePrep4 st).regs .sp=st.regs .sp ∧
    (gcMovePrep4 st).regs .si=st.regs .si ∧ (gcMovePrep4 st).regs .ax=st.regs .ax := by
  have ip1 : (gcMovePrep1 st).ip=457 := by
    change st.ip+2=457
    rw [entry]
    rfl
  have ip2 : (gcMovePrep2 st).ip=459 := by
    change (byteAluData (setIp (gcMovePrep1 st) ((gcMovePrep1 st).ip+2)) .add .dl
      (readByteOperand (gcMovePrep1 st) (.reg .dl))).ip=459
    rw [byteAlu_ip]
    change (gcMovePrep1 st).ip+2=459
    rw [ip1]
    rfl
  have ip3 : (gcMovePrep3 st).ip=461 := by
    change (gcMovePrep2 st).ip+2=461
    rw [ip2]
    rfl
  have ip4 : (gcMovePrep4 st).ip=463 := by
    change (byteAluData (setIp (gcMovePrep3 st) ((gcMovePrep3 st).ip+2)) .cmp .al
      (BitVec.ofNat 8 0)).ip=463
    rw [byteAlu_ip]
    change (gcMovePrep3 st).ip+2=463
    rw [ip3]
    rfl
  have code1 : RuntimeCodeLoaded (gcMovePrep1 st) := loaded
  have code2 : RuntimeCodeLoaded (gcMovePrep2 st) := loaded
  have code3 : RuntimeCodeLoaded (gcMovePrep3 st) := loaded
  have code4 : RuntimeCodeLoaded (gcMovePrep4 st) := loaded
  have sp1 : (gcMovePrep1 st).regs .sp=st.regs .sp := rfl
  have sp2 : (gcMovePrep2 st).regs .sp=st.regs .sp := rfl
  have sp3 : (gcMovePrep3 st).regs .sp=st.regs .sp := rfl
  have s0 : step st = some (gcMovePrep1 st) := step_runtime_loaded loaded 455 entry (by decide) (instruction := .mov (.reg .di) (.reg .dx)) (length := 2) (by decide)
  have s1 : step (gcMovePrep1 st) = some (gcMovePrep2 st) := step_runtime_loaded code1 457 ip1 (by decide) (instruction := .aluByte .add .dl (.reg .dl)) (length := 2) (by decide)
  have s2 : step (gcMovePrep2 st) = some (gcMovePrep3 st) := step_runtime_loaded code2 459 ip2 (by decide) (instruction := .alu .sub (.reg .cx) (.reg .si)) (length := 2) gc_move_prep_sub459_decode
  have s3 : step (gcMovePrep3 st) = some (gcMovePrep4 st) := step_runtime_loaded code3 461 ip3 (by decide) (instruction := .aluByte .cmp .al (.immediate (BitVec.ofNat 8 0))) (length := 2) gc_move_prep_cmp461_decode
  have runtime0 : RuntimeCore.Step st (gcMovePrep1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have outside0 : OutsideInterpreterWriteFrame st (gcMovePrep1 st) := by
    intro point outside
    rfl
  have runtime1 : RuntimeCore.Step (gcMovePrep1 st) (gcMovePrep2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have outside1 : OutsideInterpreterWriteFrame (gcMovePrep1 st) (gcMovePrep2 st) := by
    intro point outside
    rfl
  have runtime2 : RuntimeCore.Step (gcMovePrep2 st) (gcMovePrep3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have outside2 : OutsideInterpreterWriteFrame (gcMovePrep2 st) (gcMovePrep3 st) := by
    intro point outside
    rfl
  have runtime3 : RuntimeCore.Step (gcMovePrep3 st) (gcMovePrep4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s3 false⟩
  have outside3 : OutsideInterpreterWriteFrame (gcMovePrep3 st) (gcMovePrep4 st) := by
    intro point outside
    rfl
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((gcMovePrep1 st).regs .sp).toNat := by
    rw [sp1]
    exact active0
  have active2 : ¬ceiling<((gcMovePrep2 st).regs .sp).toNat := by
    rw [sp2]
    exact active0
  have active3 : ¬ceiling<((gcMovePrep3 st).regs .sp).toNat := by
    rw [sp3]
    exact active0
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat) 4 st (gcMovePrep4 st) world world [] :=
    .cpu active0 runtime0 outside0 (.cpu active1 runtime1 outside1
      (.cpu active2 runtime2 outside2 (.cpu active3 runtime3 outside3 (.zero _ _))))
  have runtime : RuntimeCore.Steps 4 st (gcMovePrep4 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.zero _))))
  obtain ⟨cpu,codeOut,ipOut⟩ := gc_move_prep_runtime loaded entry
  exact ⟨actualPrefix,cpu,runtime,codeOut,ipOut,gc_move_prep_memory st,
    gc_move_prep_reg_frame st .sp (by decide) (by decide) (by decide),
    gc_move_prep_reg_frame st .si (by decide) (by decide) (by decide),
    gc_move_prep_reg_frame st .ax (by decide) (by decide) (by decide)⟩

end SectorLisp.X86.FirmwareAdmittedGcMovePrepDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcMovePrepDraft.admitted_gc_move_prep_four_cpu_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcRelocationDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY_UNCOMPILED. Actual463 relocation only. REP's existing actual
   boot-segment frame is used directly. Original direction, source/destination,
   code and bounded saved caller-word conditions remain explicit. -/

/-- The actual REP at463 writes only within the interpreter boot segment.
   This uses the existing arbitrary-count REP execute frame, not a final-memory
   postcondition or a supplied frame for this relocation. -/
theorem gc_move_rep_actual_outside {st : State} (es : st.segments .es=0x7c0) :
    OutsideInterpreterWriteFrame st (gcMove1 st) :=
  rep_movsb_execute_outside st 2 es

private theorem gc_move_mov_six_bytes :
    (List.range 6).map (fun i => binaryByte (465+i)) =
      [0x89,0xf9,0x5a,0xc3,0xce,0x00] := by
  rfl

private theorem gc_move_mov_six_decode :
    decode ((List.range 6).map (fun i => binaryByte (465+i))) =
      some (.mov (.reg .cx) (.reg .di),2) := by
  rw [gc_move_mov_six_bytes]
  decide

private theorem gc_move_pop_one_byte :
    (List.range 1).map (fun i => binaryByte (467+i)) = [0x5a] := by
  rfl

private theorem gc_move_pop_one_decode (suffix : List Nat) :
    decode ((List.range 1).map (fun i => binaryByte (467+i)) ++ suffix) =
      some (.pop .dx,1) := by
  rw [gc_move_pop_one_byte]
  cases suffix <;> rfl

/-- REP/MOV/POP/RET form the genuine four-edge parent prefix. The final RET
   endpoint is unrestricted; the original saved DX/return-word and SP posts
   are derived by the existing REP low-memory proof. No completed collection,
   machine result or per-edge write-frame premise is assumed. -/
theorem admitted_gc_move_relocation_four_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=463)
    (forward : st.flags.direction=false)
    (cs : st.segments .cs=0x7c0) (ds : st.segments .ds=0x7c0)
    (es : st.segments .es=0x7c0) (ss : st.segments .ss=0x7c0)
    (heapDestination : 32768≤(st.regs .di).toNat)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536)
    (stackBound : (st.regs .sp).toNat+3<32768)
    (bounded : (st.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 st (gcMove4 st) world world [] ∧
    Steps 4 st (gcMove4 st) ∧ RuntimeCore.Steps 4 st (gcMove4 st) ∧
    RuntimeCodeLoaded (gcMove4 st) ∧
    (gcMove4 st).ip=loadWord st .ss (st.regs .sp+2) ∧
    (gcMove4 st).regs .dx=loadWord st .ss (st.regs .sp) ∧
    (gcMove4 st).regs .sp=st.regs .sp+4 ∧ (gcMove4 st).regs .ax=st.regs .ax := by
  have code1 : RuntimeCodeLoaded (gcMove1 st) :=
    gc_rep_runtime_loaded loaded forward cs ds es heapDestination sourceBound destinationBound
  have code2 : RuntimeCodeLoaded (gcMove2 st) := runtimeCode_setReg (runtimeCode_setIp code1 _) _ _
  have code3 : RuntimeCodeLoaded (gcMove3 st) := runtimeCode_setReg (runtimeCode_setReg (runtimeCode_setIp code2 _) _ _) _ _
  have ip1 : (gcMove1 st).ip=465 := by
    rw [gcMove1,execute_repMovsb]
    change st.ip+2=465
    rw [entry]
    rfl
  have ip2 : (gcMove2 st).ip=467 := by
    change (gcMove1 st).ip+2=467
    rw [ip1]
    rfl
  have ip3 : (gcMove3 st).ip=468 := by
    change (gcMove2 st).ip+1=468
    rw [ip2]
    rfl
  have sp1 : (gcMove1 st).regs .sp=st.regs .sp := (gc_rep_ax_sp st).2
  have sp2 : (gcMove2 st).regs .sp=st.regs .sp := by
    change (gcMove1 st).regs .sp=st.regs .sp
    exact sp1
  have sp3 : (gcMove3 st).regs .sp=st.regs .sp+2 := by
    change (gcMove2 st).regs .sp+2=st.regs .sp+2
    rw [sp2]
  have code4 : RuntimeCodeLoaded (gcMove4 st) :=
    runtimeCode_setIp (runtimeCode_setReg code3 _ _) _
  have s0 := gc_rep_runtime_step loaded entry
  have s1 : step (gcMove1 st) = some (gcMove2 st) := step_runtime_loaded code1 465 ip1 (by decide) (instruction := .mov (.reg .cx) (.reg .di)) (length := 2) gc_move_mov_six_decode
  have s2 : step (gcMove2 st) = some (gcMove3 st) :=
    step_runtime_window code2 467 1 ip2 (by decide) (by decide)
      (instruction := .pop .dx) (length := 1) gc_move_pop_one_decode
  have s3 := runtime_final_ret_step code3 ip3
  have runtime0 : RuntimeCore.Step st (gcMove1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s0 false⟩
  have runtime1 : RuntimeCore.Step (gcMove1 st) (gcMove2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s1 false⟩
  have runtime2 : RuntimeCore.Step (gcMove2 st) (gcMove3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s2 false⟩
  have runtime3 : RuntimeCore.Step (gcMove3 st) (gcMove4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices s3 false⟩
  have outside0 : OutsideInterpreterWriteFrame st (gcMove1 st) :=
    gc_move_rep_actual_outside es
  have outside1 : OutsideInterpreterWriteFrame (gcMove1 st) (gcMove2 st) := by
    intro point outside
    rfl
  have outside2 : OutsideInterpreterWriteFrame (gcMove2 st) (gcMove3 st) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (gcMove3 st) (gcMove4 st) := by
    intro point outside
    rfl
  have active0 : ¬ceiling<(st.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((gcMove1 st).regs .sp).toNat := by
    rw [sp1]
    exact active0
  have active2 : ¬ceiling<((gcMove2 st).regs .sp).toNat := by
    rw [sp2]
    exact active0
  have plusTwo : (st.regs .sp+2).toNat=(st.regs .sp).toNat+2 := by
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,two]
    omega
  have active3 : ¬ceiling<((gcMove3 st).regs .sp).toNat := by
    rw [sp3,plusTwo]
    exact Nat.not_lt_of_ge bounded
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat) 4 st (gcMove4 st) world world [] :=
    .cpu active0 runtime0 outside0
      (.cpu active1 runtime1 outside1
        (.cpu active2 runtime2 outside2
          (.cpu active3 runtime3 outside3 (.zero _ _))))
  have cpu : Steps 4 st (gcMove4 st) :=
    gc_move_runtime_steps loaded entry forward cs ds es heapDestination sourceBound destinationBound
  have runtime : RuntimeCore.Steps 4 st (gcMove4 st) :=
    .succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.zero _))))
  obtain ⟨returned,savedEnvironment,stack,ax⟩ :=
    gc_move_return forward ds es ss heapDestination sourceBound destinationBound stackBound
  exact ⟨actualPrefix,cpu,runtime,code4,returned,savedEnvironment,stack,ax⟩

end SectorLisp.X86.FirmwareAdmittedGcRelocationDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcRelocationDraft.gc_move_rep_actual_outside
#print axioms SectorLisp.X86.FirmwareAdmittedGcRelocationDraft.admitted_gc_move_relocation_four_prefix



namespace SectorLisp.X86.FirmwareAdmittedGcMoveTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedGcMovePrepDraft FirmwareAdmittedGcRelocationDraft

private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero before => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

/- SOURCE_ONLY_UNCOMPILED. Original count/frontier bounds derive the REP
resources; both four-edge actual prefixes carry their own write frames. -/

/-- The eight actual455 tail edges preserve their admitted parent guards.
Original finite heap/resources yield all REP source/destination bounds and
full heap/return/environment/SP/AX posts. No REP-count or frame oracle. -/
theorem admitted_gc_move_tail_eight_prefix {Protected : Address → Prop}
    {st : State} {h : Heap} {mark base count ceiling : Nat} (world : BiosWorld)
    (heap : StagedHeap st h mark base (base+count)) (closed : OldClosed h mark)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=455)
    (cs : st.segments .cs=0x7c0) (es : st.segments .es=0x7c0) (ss : st.segments .ss=0x7c0)
    (forward : st.flags.direction=false)
    (si : st.regs .si=encodeCell base) (dx : st.regs .dx=encodeCell mark)
    (stack : (st.regs .sp).toNat+3<32768)
    (bounded : (st.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      8 st (gcMove4 (gcMovePrep4 st)) world world [] ∧
    Steps 8 st (gcMove4 (gcMovePrep4 st)) ∧ RuntimeCore.Steps 8 st (gcMove4 (gcMovePrep4 st)) ∧
    MachineHeap (gcMove4 (gcMovePrep4 st)) (C.compactHeap h mark base count) (mark+count) ∧
    (gcMove4 (gcMovePrep4 st)).ip=loadWord st .ss (st.regs .sp+2) ∧
    (gcMove4 (gcMovePrep4 st)).regs .dx=loadWord st .ss (st.regs .sp) ∧
    (gcMove4 (gcMovePrep4 st)).regs .sp=st.regs .sp+4 ∧
    (gcMove4 (gcMovePrep4 st)).regs .ax=st.regs .ax := by
  let prep := gcMovePrep4 st
  have stageMemory : prep.memory = st.memory := gc_move_prep_memory st
  have stageSegments : prep.segments = st.segments := gc_move_prep_segments st
  have prepCs : prep.segments .cs = 0x7c0 := by rw [stageSegments]; exact cs
  have prepDs : prep.segments .ds = 0x7c0 := by rw [stageSegments]; exact heap.ds
  have prepEs : prep.segments .es = 0x7c0 := by rw [stageSegments]; exact es
  have prepSs : prep.segments .ss = 0x7c0 := by rw [stageSegments]; exact ss
  have prepForward : prep.flags.direction = false := (gc_move_prep_direction st).trans forward
  have prepSi : prep.regs .si = encodeCell base := by
    rw [gc_move_prep_reg_frame st .si (by decide) (by decide) (by decide)]
    exact si
  have prepDi : prep.regs .di = encodeCell mark := (gc_move_prep_di_cx st).1.trans dx
  have prepCx : prep.regs .cx = BitVec.ofNat 16 (4 * count) := gc_move_prep_count heap si
  have prepSp : prep.regs .sp = st.regs .sp :=
    gc_move_prep_reg_frame st .sp (by decide) (by decide) (by decide)
  have prepAx : prep.regs .ax = st.regs .ax :=
    gc_move_prep_reg_frame st .ax (by decide) (by decide) (by decide)
  have capacity : base + count < 8192 := heap.capacity
  have order : mark ≤ base := heap.order
  have countNat : (prep.regs .cx).toNat = 4 * count := by
    rw [prepCx]
    simp only [BitVec.toNat_ofNat]
    omega
  have siNat : (prep.regs .si).toNat = 32768 + 4 * base := by
    rw [prepSi, encodeCell_toNat (by omega)]
  have diNat : (prep.regs .di).toNat = 32768 + 4 * mark := by
    rw [prepDi, encodeCell_toNat (by omega)]
  have heapDestination : 32768 ≤ (prep.regs .di).toNat := by rw [diNat]; omega
  have sourceBound : (prep.regs .si).toNat + (prep.regs .cx).toNat < 65536 := by
    rw [siNat, countNat]
    omega
  have destinationBound : (prep.regs .di).toNat + (prep.regs .cx).toNat < 65536 := by
    rw [diNat, countNat]
    omega
  obtain ⟨prepPrefix,_,prepRuntime,prepCode,prepEntry,_,_,_,_⟩ :=
    admitted_gc_move_prep_four_cpu_prefix (Protected := Protected) (ceiling := ceiling) world loaded entry (by omega)
  obtain ⟨relocationPrefix,_,relocationRuntime,_,_,_,_,_⟩ :=
    admitted_gc_move_relocation_four_prefix (Protected := Protected) (ceiling := ceiling) world prepCode prepEntry
      prepForward prepCs prepDs prepEs prepSs heapDestination sourceBound destinationBound
      (by rw [prepSp]; exact stack) (by rw [prepSp]; exact bounded)
  have actualPrefix : AdmittedBiosPrefix Protected (fun state => ceiling<(state.regs .sp).toNat)
      8 st (gcMove4 (gcMovePrep4 st)) world world [] := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix prepPrefix relocationPrefix
  obtain ⟨originalPrefix,outHeap,returned,environment,outSp,outAx⟩ :=
    gc_move_tail_stack_prefix heap closed loaded entry cs es ss forward si dx stack
  exact ⟨actualPrefix,originalPrefix.trace,runtime_append prepRuntime relocationRuntime,
    outHeap,returned,environment,outSp,outAx⟩

end SectorLisp.X86.FirmwareAdmittedGcMoveTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcMoveTailDraft.admitted_gc_move_tail_eight_prefix

namespace SectorLisp.X86.FirmwareAdmittedGcCollectionBudgetDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft
open FirmwareAdmittedGcCopyBudgetDraft FirmwareAdmittedGcCallDraft FirmwareAdmittedGcMoveTailDraft

/- SOURCE_ONLY_UNCOMPILED. Complete original448 collection semantics and
resources are retained; actual admitted prefixes come from derived CPU frames.
No child-success, desired result, frame oracle or inverse erasure is used. -/

private theorem word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide
private theorem word_four : (4 : Word) = BitVec.ofNat 16 4 := by decide
private theorem word_six : (6 : Word) = BitVec.ofNat 16 6 := by decide

theorem gc_collection_lisp_admitted_stack_budget {Protected : Address → Prop}
    (world : BiosWorld) {src : Heap} {mark base : Nat} {p : Ptr} {v : Value}
    {st : State} (heap : MachineHeap st src base) (ordered : HeapOrdered src)
    (value : Represents src p v) (order : mark ≤ base)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 448)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2)
    (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap base p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512 + 4 * (v.depth+1) ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat + 5 < 32768)
    (capacity : base + v.cells < 8192) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      copy src mark (v.depth+1) src base p = some r ∧
      Steps steps st out ∧
      C.HeapCollect mark src base p (C.compactHeap r.heap mark base (r.next-base))
        (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      MachineHeap out (C.compactHeap r.heap mark base (r.next-base)) (mark+(r.next-base)) ∧
      out.regs .ax = encodePtr (mapPtr (C.renumber mark base) r.root) ∧
      PtrInHeap (mark+(r.next-base)) (mapPtr (C.renumber mark base) r.root) ∧
      Represents (C.compactHeap r.heap mark base (r.next-base)) (mapPtr (C.renumber mark base) r.root) v ∧
      OldAgree src (C.compactHeap r.heap mark base (r.next-base)) mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address=st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      steps = 16+23*(r.next-base) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) steps st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
        steps st out world world [] := by
  have initial := initial_stagedHeap heap order
  obtain ⟨callSteps,callHeap,callCode,callIp⟩ := gc_call_stack_prefix initial loaded entry cs ss
    (by omega) (by omega)
  obtain ⟨callAdmitted,_,_,_,_,_,_,_⟩ :=
    admitted_gc_call_four_cpu_prefix (Protected := Protected) (ceiling := (st.regs .sp).toNat+4) world
      initial loaded entry cs ss (by omega) (by omega) (by omega)
  let called := gcCall4 st
  have callSp : called.regs .sp = st.regs .sp := gc_call_regs st .sp
  have env : GcEnvironment called mark base := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [gc_call_segments]; exact cs
    · rw [gc_call_segments]; exact ss
    · exact (gc_call_regs st .bx).trans bx
    · exact (gc_call_regs st .si).trans heap.frontier
    · exact (gc_call_regs st .dx).trans savedMark
  have calledRoot : called.regs .di = encodePtr p := (gc_call_regs st .di).trans root
  have calledHeap := stagedHeap_initial_machineHeap callHeap
  have calledStage := initial_stagedHeap calledHeap order
  obtain ⟨r,copied,lower,upper,fresh⟩ := copy_complete value
    (stagedHeap_freshFrom calledStage) order (show v.depth < v.depth+1 from by omega)
  obtain ⟨body,bodySteps,post,bodyCost,bodyPrefix,bodyAdmitted⟩ :=
    gc_machine_copy_admitted_stack_budget (Protected := Protected) world calledHeap.children
    (heapOrdered_oldClosed ordered mark) copied (fun _ _ => rfl)
    calledStage callCode callIp env calledRoot bound (by rw [callSp]; exact stack)
    (by rw [callSp]; omega) (by omega)
  let count := r.next-base
  have nextEq : r.next = base+count := by dsimp [count]; omega
  have moveHeap : StagedHeap body r.heap mark base (base+count) := by
    rw [← nextEq]; exact post.heap
  have moveEnv := env.afterPost post
  have moveSp : body.regs .sp = st.regs .sp+BitVec.ofNat 16 2 := by
    rw [post.sp,callSp,word_two]
  have moveIp : body.ip = 455 := post.returned.trans (gc_call_return_word entry)
  have moveEs : body.segments .es = 0x7c0 := by
    rw [post.segments,gc_call_segments]; exact es
  have moveForward : body.flags.direction = false :=
    post.direction.trans ((gc_call_direction st).trans forward)
  have plusTwo : (st.regs .sp+BitVec.ofNat 16 2).toNat = (st.regs .sp).toNat+2 := by
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have plusFour : (st.regs .sp+BitVec.ofNat 16 4).toNat = (st.regs .sp).toNat+4 := by
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have moveStack : (body.regs .sp).toNat+3 < 32768 := by rw [moveSp,plusTwo]; omega
  obtain ⟨logical,tailSteps,represented,result,tree⟩ := gc_move_lisp_boundary copied nextEq value ordered
    moveHeap post.code moveIp moveEnv.cs moveEs moveEnv.ss moveForward moveEnv.si moveEnv.dx moveStack post.root
  have copiedOrdered := (copy_heap_ordered copied ordered order).1
  obtain ⟨tailTrace,tailHeap,tailReturn,tailEnvironment,tailSp,tailAx⟩ := gc_move_tail_stack_prefix moveHeap
    (heapOrdered_oldClosed copiedOrdered mark) post.code moveIp moveEnv.cs moveEs moveEnv.ss
    moveForward moveEnv.si moveEnv.dx moveStack
  obtain ⟨tailAdmitted,_,_,_,_,_,_,_⟩ :=
    admitted_gc_move_tail_eight_prefix (Protected := Protected) (ceiling := (st.regs .sp).toNat+4) world moveHeap
      (heapOrdered_oldClosed copiedOrdered mark) post.code moveIp moveEnv.cs moveEs moveEnv.ss
      moveForward moveEnv.si moveEnv.dx moveStack (by rw [moveSp,plusTwo]; omega)
  have environmentWord : loadWord body .ss (body.regs .sp) =
      loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) := by
    rw [moveSp]
    exact (gc_post_caller_word post env.ss (offset := st.regs .sp+BitVec.ofNat 16 2)
      (by rw [callSp,plusTwo]; omega) (by rw [plusTwo]; omega)).trans
      (gc_call_caller_word entry ss (by omega) (offset := st.regs .sp+BitVec.ofNat 16 2)
        (by rw [plusTwo]; omega) (by rw [plusTwo]; omega))
  have returnOffset : body.regs .sp+2 = st.regs .sp+BitVec.ofNat 16 4 := by
    rw [moveSp,word_two]
    apply BitVec.eq_of_toNat_eq
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have callerWord : loadWord body .ss (body.regs .sp+2) =
      loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) := by
    rw [returnOffset]
    exact (gc_post_caller_word post env.ss (offset := st.regs .sp+BitVec.ofNat 16 4)
      (by rw [callSp,plusFour]; omega) (by rw [plusFour]; omega)).trans
      (gc_call_caller_word entry ss (by omega) (offset := st.regs .sp+BitVec.ofNat 16 4)
        (by rw [plusFour]; omega) (by rw [plusFour]; omega))
  have agree : OldAgree src (C.compactHeap r.heap mark base count) mark := by
    intro a old
    rw [C.compactHeap_old r.heap mark base count a old]
    exact copy_source_prefix_frame copied (C.regionClosed_initial (heapOrdered_oldClosed ordered mark))
      order (Nat.le_refl _) a (by omega)
  have callCovered := callSteps.weaken
    (show (st.regs .sp).toNat+2≤(st.regs .sp).toNat+4 from by omega)
  have bodyCovered := bodyPrefix.weaken
    (show (called.regs .sp).toNat≤(st.regs .sp).toNat+4 from by rw [callSp]; omega)
  have tailCovered := tailTrace.weaken
    (show (body.regs .sp).toNat+2≤(st.regs .sp).toNat+4 from by rw [moveSp,plusTwo]; omega)
  have wholePrefix := (callCovered.append bodyCovered).append tailCovered
  have bodyAdmittedCovered := bodyAdmitted.weaken_stack_ceiling
    (show (called.regs .sp).toNat≤(st.regs .sp).toNat+4 from by rw [callSp]; omega)
  have wholeAdmitted : AdmittedBiosPrefix Protected
      (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
      ((4+bodySteps)+8) st (gcMove4 (gcMovePrep4 body)) world world [] := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix
      (AdmittedBiosPrefix.append_prefix callAdmitted bodyAdmittedCovered) tailAdmitted
  let out := gcMove4 (gcMovePrep4 body)
  refine ⟨r,out,(4+bodySteps)+8,copied,wholePrefix.trace,
    logical,represented,result,mapped_ptr_bound post.heap.order post.heap.lower post.rootBound post.rootAllowed,
    tree,agree,tailReturn.trans callerWord,
    tailEnvironment.trans environmentWord,?_,?_,?_,?_,?_,?_,wholePrefix,wholeAdmitted⟩
  · rw [tailSp,moveSp,word_four,word_six]
    apply BitVec.eq_of_toNat_eq
    have sBound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro address outside
    have bodyOutside : GcOutside called base r.next (v.depth+1) address := by
      unfold CollectionOutside at outside
      unfold GcOutside
      rw [callSp]
      rcases outside with low | ⟨above,below⟩ | high
      · exact Or.inl low
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · exact Or.inr (Or.inr high)
    have heapOutside : address.toNat < 64512+4*mark ∨ 64512+4*(mark+count) ≤ address.toNat := by
      unfold CollectionOutside at outside
      rcases outside with low | ⟨above,below⟩ | high
      · exact Or.inl (by omega)
      · exact Or.inl below
      · exact Or.inr (by omega)
    have callOutside : address.toNat < 31744+(st.regs .sp).toNat ∨
        31744+(st.regs .sp).toNat+2 ≤ address.toNat := by
      unfold CollectionOutside at outside
      rcases outside with low | ⟨above,below⟩ | high
      · exact Or.inl (by omega)
      · exact Or.inr above
      · exact Or.inr (by omega)
    exact (gc_move_heap_byte_frame moveHeap moveEs moveForward moveEnv.si moveEnv.dx heapOutside).trans
      ((post.outsideBytes address bodyOutside).trans (gc_call_byte_frame entry ss (by omega) callOutside))
  · exact (gc_move_segments body).trans (post.segments.trans (gc_call_segments st))
  · exact (gc_move_direction body).trans (post.direction.trans (gc_call_direction st))
  · intro reg ax cx dx di si sp
    have afterBody := post.registers reg ax di sp cx
    have afterCall : called.regs reg = st.regs reg := by
      change (gcCall4 st).regs reg = st.regs reg
      cases reg <;> simp only [gc_call_regs] <;> contradiction
    exact (gc_move_register_frame body reg cx dx di si sp).trans (afterBody.trans afterCall)

  · rw [bodyCost]
    omega

end SectorLisp.X86.FirmwareAdmittedGcCollectionBudgetDraft

#print axioms SectorLisp.X86.FirmwareAdmittedGcCollectionBudgetDraft.gc_collection_lisp_admitted_stack_budget
