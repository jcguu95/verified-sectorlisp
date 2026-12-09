import SectorLisp.X86.AdmittedGcOuterKernelCheck
import SectorLisp.X86.EvalGcTailStackBudget
import SectorLisp.X86.GcCollectionStackBudget
import SectorLisp.X86.GcCopyStackBudget
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.GcStackPrefixEntry
import SectorLisp.X86.GcContinue
import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.GcFinish
import SectorLisp.X86.GcCollectionStackPieces
import SectorLisp.X86.EvalGcPaddingStackPrefix


namespace SectorLisp.X86.FirmwareAdmittedEvalGcPaddingDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. Six actual NOPs and ADD DL,DL preserve RAM
and SP. DX itself is not claimed to be unchanged. -/

/-- The actual440→448 padding prefix retains all original CPU frames,
code and parent SP guards. The final byte arithmetic changes DX as specified;
no completed GC outcome or external write-frame hypothesis is supplied. -/
theorem admitted_eval_gc_padding_seven_cpu_prefix {Protected : Address → Prop}
    {st : State} {ceiling : Nat} (world : BiosWorld)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=440)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      7 st (evalGcPadding7 st) world world [] ∧
    Steps 7 st (evalGcPadding7 st) ∧ RuntimeCore.Steps 7 st (evalGcPadding7 st) ∧
    RuntimeCodeLoaded (evalGcPadding7 st) ∧ (evalGcPadding7 st).ip=448 ∧
    (evalGcPadding7 st).regs .sp=st.regs .sp ∧
    (evalGcPadding7 st).memory=st.memory ∧ (evalGcPadding7 st).segments=st.segments := by
  have frame1 : EvalGcPaddingFrame st (evalGcPadding1 st) := eval_gc_padding_action_frame .nop0 st
  have ip1 : (evalGcPadding1 st).ip=441 := by
    change st.ip+1=441
    rw [entry]
    rfl
  have code1 : RuntimeCodeLoaded (evalGcPadding1 st) := by
    intro j inside
    simpa [frame1.memory,frame1.segments] using loaded j inside
  have sp1 : (evalGcPadding1 st).regs .sp=st.regs .sp :=
    (frame1.registers .sp (by decide))
  have action1 : step st=some (evalGcPadding1 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) loaded 440 entry (by decide) (by decide)
  have frame2 : EvalGcPaddingFrame (evalGcPadding1 st) (evalGcPadding2 st) := eval_gc_padding_action_frame .nop1 (evalGcPadding1 st)
  have ip2 : (evalGcPadding2 st).ip=442 := by
    change (evalGcPadding1 st).ip+1=442
    rw [ip1]
    rfl
  have code2 : RuntimeCodeLoaded (evalGcPadding2 st) := by
    intro j inside
    simpa [frame2.memory,frame2.segments] using code1 j inside
  have sp2 : (evalGcPadding2 st).regs .sp=st.regs .sp :=
    (frame2.registers .sp (by decide)).trans sp1
  have action2 : step (evalGcPadding1 st)=some (evalGcPadding2 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code1 441 ip1 (by decide) (by decide)
  have frame3 : EvalGcPaddingFrame (evalGcPadding2 st) (evalGcPadding3 st) := eval_gc_padding_action_frame .nop2 (evalGcPadding2 st)
  have ip3 : (evalGcPadding3 st).ip=443 := by
    change (evalGcPadding2 st).ip+1=443
    rw [ip2]
    rfl
  have code3 : RuntimeCodeLoaded (evalGcPadding3 st) := by
    intro j inside
    simpa [frame3.memory,frame3.segments] using code2 j inside
  have sp3 : (evalGcPadding3 st).regs .sp=st.regs .sp :=
    (frame3.registers .sp (by decide)).trans sp2
  have action3 : step (evalGcPadding2 st)=some (evalGcPadding3 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code2 442 ip2 (by decide) (by decide)
  have frame4 : EvalGcPaddingFrame (evalGcPadding3 st) (evalGcPadding4 st) := eval_gc_padding_action_frame .nop3 (evalGcPadding3 st)
  have ip4 : (evalGcPadding4 st).ip=444 := by
    change (evalGcPadding3 st).ip+1=444
    rw [ip3]
    rfl
  have code4 : RuntimeCodeLoaded (evalGcPadding4 st) := by
    intro j inside
    simpa [frame4.memory,frame4.segments] using code3 j inside
  have sp4 : (evalGcPadding4 st).regs .sp=st.regs .sp :=
    (frame4.registers .sp (by decide)).trans sp3
  have action4 : step (evalGcPadding3 st)=some (evalGcPadding4 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code3 443 ip3 (by decide) (by decide)
  have frame5 : EvalGcPaddingFrame (evalGcPadding4 st) (evalGcPadding5 st) := eval_gc_padding_action_frame .nop4 (evalGcPadding4 st)
  have ip5 : (evalGcPadding5 st).ip=445 := by
    change (evalGcPadding4 st).ip+1=445
    rw [ip4]
    rfl
  have code5 : RuntimeCodeLoaded (evalGcPadding5 st) := by
    intro j inside
    simpa [frame5.memory,frame5.segments] using code4 j inside
  have sp5 : (evalGcPadding5 st).regs .sp=st.regs .sp :=
    (frame5.registers .sp (by decide)).trans sp4
  have action5 : step (evalGcPadding4 st)=some (evalGcPadding5 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code4 444 ip4 (by decide) (by decide)
  have frame6 : EvalGcPaddingFrame (evalGcPadding5 st) (evalGcPadding6 st) := eval_gc_padding_action_frame .nop5 (evalGcPadding5 st)
  have ip6 : (evalGcPadding6 st).ip=446 := by
    change (evalGcPadding5 st).ip+1=446
    rw [ip5]
    rfl
  have code6 : RuntimeCodeLoaded (evalGcPadding6 st) := by
    intro j inside
    simpa [frame6.memory,frame6.segments] using code5 j inside
  have sp6 : (evalGcPadding6 st).regs .sp=st.regs .sp :=
    (frame6.registers .sp (by decide)).trans sp5
  have action6 : step (evalGcPadding5 st)=some (evalGcPadding6 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code5 445 ip5 (by decide) (by decide)
  have frame7 : EvalGcPaddingFrame (evalGcPadding6 st) (evalGcPadding7 st) := eval_gc_padding_action_frame .adjustDl (evalGcPadding6 st)
  have ip7 : (evalGcPadding7 st).ip=448 := by
    change (byteAluData (setIp (evalGcPadding6 st) ((evalGcPadding6 st).ip+2)) .add .dl
      (readByteOperand (evalGcPadding6 st) (.reg .dl))).ip=448
    rw [byteAlu_ip]
    change (evalGcPadding6 st).ip+2=448
    rw [ip6]
    rfl
  have code7 : RuntimeCodeLoaded (evalGcPadding7 st) := by
    intro j inside
    simpa [frame7.memory,frame7.segments] using code6 j inside
  have sp7 : (evalGcPadding7 st).regs .sp=st.regs .sp :=
    (frame7.registers .sp (by decide)).trans sp6
  have action7 : step (evalGcPadding6 st)=some (evalGcPadding7 st) :=
    step_runtime_loaded (instruction := .aluByte .add .dl (.reg .dl)) (length := 2) code6 446 ip6 (by decide) (by decide)
  have runtime0 : RuntimeCore.Step st (evalGcPadding1 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action1 false⟩
  have outside0 : OutsideInterpreterWriteFrame st (evalGcPadding1 st) := by
    intro point outside
    rw [frame1.memory]
  have runtime1 : RuntimeCore.Step (evalGcPadding1 st) (evalGcPadding2 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action2 false⟩
  have outside1 : OutsideInterpreterWriteFrame (evalGcPadding1 st) (evalGcPadding2 st) := by
    intro point outside
    rw [frame2.memory]
  have runtime2 : RuntimeCore.Step (evalGcPadding2 st) (evalGcPadding3 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action3 false⟩
  have outside2 : OutsideInterpreterWriteFrame (evalGcPadding2 st) (evalGcPadding3 st) := by
    intro point outside
    rw [frame3.memory]
  have runtime3 : RuntimeCore.Step (evalGcPadding3 st) (evalGcPadding4 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action4 false⟩
  have outside3 : OutsideInterpreterWriteFrame (evalGcPadding3 st) (evalGcPadding4 st) := by
    intro point outside
    rw [frame4.memory]
  have runtime4 : RuntimeCore.Step (evalGcPadding4 st) (evalGcPadding5 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action5 false⟩
  have outside4 : OutsideInterpreterWriteFrame (evalGcPadding4 st) (evalGcPadding5 st) := by
    intro point outside
    rw [frame5.memory]
  have runtime5 : RuntimeCore.Step (evalGcPadding5 st) (evalGcPadding6 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action6 false⟩
  have outside5 : OutsideInterpreterWriteFrame (evalGcPadding5 st) (evalGcPadding6 st) := by
    intro point outside
    rw [frame6.memory]
  have runtime6 : RuntimeCore.Step (evalGcPadding6 st) (evalGcPadding7 st) :=
    ⟨false,RuntimeCore.core_step_all_choices action7 false⟩
  have outside6 : OutsideInterpreterWriteFrame (evalGcPadding6 st) (evalGcPadding7 st) := by
    intro point outside
    rw [frame7.memory]
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((evalGcPadding1 st).regs .sp).toNat := by
    rw [sp1]
    exact active0
  have active2 : ¬ceiling<((evalGcPadding2 st).regs .sp).toNat := by
    rw [sp2]
    exact active0
  have active3 : ¬ceiling<((evalGcPadding3 st).regs .sp).toNat := by
    rw [sp3]
    exact active0
  have active4 : ¬ceiling<((evalGcPadding4 st).regs .sp).toNat := by
    rw [sp4]
    exact active0
  have active5 : ¬ceiling<((evalGcPadding5 st).regs .sp).toNat := by
    rw [sp5]
    exact active0
  have active6 : ¬ceiling<((evalGcPadding6 st).regs .sp).toNat := by
    rw [sp6]
    exact active0
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat) 7 st (evalGcPadding7 st) world world [] :=
    (.cpu active0 runtime0 outside0 (.cpu active1 runtime1 outside1 (.cpu active2 runtime2 outside2 (.cpu active3 runtime3 outside3 (.cpu active4 runtime4 outside4 (.cpu active5 runtime5 outside5 (.cpu active6 runtime6 outside6 (.zero _ _))))))))
  have runtime : RuntimeCore.Steps 7 st (evalGcPadding7 st) :=
    (.succ runtime0 (.succ runtime1 (.succ runtime2 (.succ runtime3 (.succ runtime4 (.succ runtime5 (.succ runtime6 (.zero _))))))))
  obtain ⟨corePrefix,originalCode,originalIp⟩ := eval_gc_padding_stack_prefix loaded entry
  have memory : (evalGcPadding7 st).memory=st.memory :=
    frame7.memory.trans (frame6.memory.trans (frame5.memory.trans
      (frame4.memory.trans (frame3.memory.trans (frame2.memory.trans frame1.memory)))))
  have segments : (evalGcPadding7 st).segments=st.segments :=
    frame7.segments.trans (frame6.segments.trans (frame5.segments.trans
      (frame4.segments.trans (frame3.segments.trans (frame2.segments.trans frame1.segments)))))
  exact ⟨actualPrefix,corePrefix.trace,runtime,code7,ip7,sp7,memory,segments⟩

end SectorLisp.X86.FirmwareAdmittedEvalGcPaddingDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalGcPaddingDraft.admitted_eval_gc_padding_seven_cpu_prefix

namespace SectorLisp.X86.FirmwareAdmittedEvalGcTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedGcCollectionBudgetDraft FirmwareAdmittedEvalGcPaddingDraft

/- SOURCE_ONLY_UNCOMPILED. All original440 tail posts and atomic-field
resources are retained, with genuine SAME admission and compatibility. -/

private theorem budget_tail_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem budget_tail_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

theorem eval_gc_tail_admitted_stack_budget {Protected : Address → Prop}
    (world : BiosWorld) {semantic : AssemblyLisp.EvalState} {st : State}
    {mark symbolEnd : Nat} {p : Ptr} {v : Value}
    (rep : EvalMemoryRep semantic st) (valid : HeapInvariant semantic.data.heap semantic.data.next)
    (value : Represents semantic.data.heap p v) (order : mark ≤ semantic.data.next)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 440)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2) (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap semantic.data.next p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512+4*(v.depth+1) ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5 < 32768)
    (capacity : semantic.data.next+v.cells < 8192)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr mark car ∧ OldPtr mark cdr)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      copy semantic.data.heap mark (v.depth+1) semantic.data.heap semantic.data.next p = some r ∧
      let heap := C.compactHeap r.heap mark semantic.data.next (r.next-semantic.data.next)
      let next := mark+(r.next-semantic.data.next)
      let relocated := mapPtr (C.renumber mark semantic.data.next) r.root
      ArchitectureCore.Steps (7+steps) st out ∧
      EvalMemoryRep (AssemblyLisp.collect semantic heap next) out ∧ RuntimeCodeLoaded out ∧
      HeapInvariant heap next ∧ PtrInHeap next relocated ∧ out.regs .ax = encodePtr relocated ∧
      Represents heap relocated v ∧ C.HeapCollect mark semantic.data.heap semantic.data.next p heap next relocated ∧
      OldAgree semantic.data.heap heap mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address = st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      out.flags.interrupt = st.flags.interrupt ∧ out.flags.trap = st.flags.trap ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      (∀ actual, ArchitectureCore.Steps (7+steps) st actual → actual = out) ∧
      steps = 16+23*(r.next-semantic.data.next) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) (7+steps) st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
        (7+steps) st out world world [] := by
  have frame := eval_gc_padding_frame st
  have paddingRun := eval_gc_padding_execution loaded entry
  have preparedRep := eval_gc_padding_eval_memory rep
  have preparedCode : RuntimeCodeLoaded (evalGcPadding7 st) := by
    intro i inside
    simpa [frame.memory,frame.segments] using loaded i inside
  have preparedStack := frame.registers .sp (by decide)
  have preparedMark : loadWord (evalGcPadding7 st) .ss ((evalGcPadding7 st).regs .sp) = encodeCell mark := by
    simpa [loadWord,frame.memory,frame.segments,preparedStack] using savedMark
  obtain ⟨r,out,steps,copied,trace,logical,outputHeap,result,resultBound,tree,agree,
    returned,environment,stackResult,outside,segments,direction,registers,cost,gcPrefix,gcAdmitted⟩ :=
    gc_collection_lisp_admitted_stack_budget (Protected := Protected) world preparedRep.heap valid.ordered value order preparedCode paddingRun.2.1
      ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
      ((congrFun frame.segments .es).trans es) ((frame.registers .bx (by decide)).trans bx)
      (frame.direction.trans forward) ((frame.registers .ax (by decide)).trans root) bound preparedMark
      (by rw [preparedStack]; exact stack) (by rw [preparedStack]; exact stackUpper) capacity
  have outputValid := copy_compact_heap_invariant copied valid order
  have controlFlags := core_steps_control_flags trace
  have cache : out.regs .bp = (evalGcPadding7 st).regs .bp :=
    registers .bp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have represented := eval_memory_collection preparedRep outputHeap fields (by omega) outside segments cache
    (by rw [preparedStack]; exact floor)
  have byteFrame : ∀ address, CollectionOutside st mark r.next (v.depth+1) address →
      out.memory address = st.memory address := by
    intro address outsideSource
    have outsidePrepared : CollectionOutside (evalGcPadding7 st) mark r.next (v.depth+1) address := by
      simpa [CollectionOutside,preparedStack] using outsideSource
    exact (outside address outsidePrepared).trans (congrFun frame.memory address)
  have allSegments : out.segments = st.segments := segments.trans frame.segments
  have outCode := gc_collection_frame_runtime_code loaded byteFrame allSegments cs stack
  have allReturned : out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) := by
    simpa [loadWord,frame.memory,frame.segments,preparedStack] using returned
  have allEnvironment : out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) := by
    simpa [loadWord,frame.memory,frame.segments,preparedStack] using environment
  have allStack : out.regs .sp = st.regs .sp+6 := by rw [stackResult,preparedStack]
  obtain ⟨paddingPrefix,paddingCode,paddingIp⟩ := eval_gc_padding_stack_prefix loaded entry
  have paddingCovered := paddingPrefix.weaken
    (show (st.regs .sp).toNat≤(st.regs .sp).toNat+4 from by omega)
  have gcCovered : CoreStackPrefix ((st.regs .sp).toNat+4) steps (evalGcPadding7 st) out := by
    simpa only [preparedStack] using gcPrefix
  have wholePrefix := paddingCovered.append gcCovered
  obtain ⟨paddingAdmitted,_,_,_,_,_,_,_⟩ :=
    admitted_eval_gc_padding_seven_cpu_prefix (Protected := Protected) (ceiling := (st.regs .sp).toNat+4) world
      loaded entry (by omega)
  have gcAdmittedOriginal : AdmittedBiosPrefix Protected
      (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
      steps (evalGcPadding7 st) out world world [] := by
    simpa only [preparedStack] using gcAdmitted
  have wholeAdmitted : AdmittedBiosPrefix Protected
      (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
      (7+steps) st out world world [] := by
    simpa only [List.nil_append] using AdmittedBiosPrefix.append_prefix paddingAdmitted gcAdmittedOriginal
  refine ⟨r,out,steps,copied,ArchitectureCore.core_steps_lift wholePrefix.trace,represented,outCode,
    outputValid,resultBound,result,tree,logical,agree,allReturned,allEnvironment,allStack,byteFrame,allSegments,
    direction.trans frame.direction,controlFlags.2.1.trans frame.interrupt,controlFlags.2.2.trans frame.trap,?_,?_,cost,wholePrefix,wholeAdmitted⟩
  · intro reg notAx notCx notDx notDi notSi notSp
    exact (registers reg notAx notCx notDx notDi notSi notSp).trans (frame.registers reg notDx)
  · intro actual observed
    obtain ⟨middle,prefixRun,suffixRun⟩ := budget_tail_split (n := 7) (m := steps) observed
    have same := paddingRun.2.2.2 middle prefixRun
    cases same
    exact ArchitectureCore.core_trace_exact trace suffixRun

theorem eval_gc_tail_admitted_first_sp_return {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyLisp.EvalState} {st : State}
    {mark symbolEnd : Nat} {p : Ptr} {v : Value}
    (rep : EvalMemoryRep semantic st) (valid : HeapInvariant semantic.data.heap semantic.data.next)
    (value : Represents semantic.data.heap p v) (order : mark ≤ semantic.data.next)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 440)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (es : st.segments .es = 0x7c0) (bx : st.regs .bx = 2) (forward : st.flags.direction = false)
    (root : st.regs .ax = encodePtr p) (bound : PtrInHeap semantic.data.next p)
    (savedMark : loadWord st .ss (st.regs .sp) = encodeCell mark)
    (stack : 512+4*(v.depth+1) ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5 < 32768)
    (capacity : semantic.data.next+v.cells < 8192)
    (fields : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr mark car ∧ OldPtr mark cdr)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*(v.depth+1)) (world : BiosWorld)
    (initial : Compatible st world) :
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      copy semantic.data.heap mark (v.depth+1) semantic.data.heap semantic.data.next p = some r ∧
      let heap := C.compactHeap r.heap mark semantic.data.next (r.next-semantic.data.next)
      let next := mark+(r.next-semantic.data.next)
      let relocated := mapPtr (C.renumber mark semantic.data.next) r.root
      ArchitectureCore.Steps (7+steps) st out ∧
      EvalMemoryRep (AssemblyLisp.collect semantic heap next) out ∧ RuntimeCodeLoaded out ∧
      HeapInvariant heap next ∧ PtrInHeap next relocated ∧ out.regs .ax = encodePtr relocated ∧
      Represents heap relocated v ∧ C.HeapCollect mark semantic.data.heap semantic.data.next p heap next relocated ∧
      OldAgree semantic.data.heap heap mark ∧
      out.ip = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 4) ∧
      out.regs .dx = loadWord st .ss (st.regs .sp+BitVec.ofNat 16 2) ∧
      out.regs .sp = st.regs .sp+6 ∧
      (∀ address, CollectionOutside st mark r.next (v.depth+1) address → out.memory address = st.memory address) ∧
      out.segments = st.segments ∧ out.flags.direction = st.flags.direction ∧
      out.flags.interrupt = st.flags.interrupt ∧ out.flags.trap = st.flags.trap ∧
      (∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .dx → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
        out.regs reg = st.regs reg) ∧
      (∀ actual, ArchitectureCore.Steps (7+steps) st actual → actual = out) ∧
      steps = 16+23*(r.next-semantic.data.next) ∧
      CoreStackPrefix ((st.regs .sp).toNat+4) (7+steps) st out ∧
      AdmittedBiosPrefix Protected (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat)
        (7+steps) st out world world [] ∧
      AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat+4<(current.regs .sp).toNat)
        (7+steps) st out world world [] ∧ Compatible out world ∧
      (∀ observedCount actual after events,
        AdmittedBiosUntil Protected (fun current => (st.regs .sp).toNat+4<(current.regs .sp).toNat)
          observedCount st actual world after events →
        observedCount=7+steps ∧ actual=out ∧ after=world ∧ events=[] ∧ Compatible actual after) := by
  obtain ⟨r,out,steps,copied,trace,represented,code,outputValid,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,byteFrame,segments,direction,interrupt,trap,registers,allActual,cost,stackPrefix,admittedPrefix⟩ :=
    eval_gc_tail_admitted_stack_budget (Protected := Protected) world rep valid value order loaded entry cs ss es bx forward root bound
      savedMark stack stackUpper capacity fields floor
  have outSp : (out.regs .sp).toNat=(st.regs .sp).toNat+6 := by
    rw [stackResult]
    have six : (6 : Word).toNat=6 := by decide
    simp only [BitVec.toNat_add,six]
    omega
  have crossed : (st.regs .sp).toNat+4<(out.regs .sp).toNat := by rw [outSp]; omega
  have actualReturn : AdmittedBiosUntil Protected
      (fun state => (st.regs .sp).toNat+4<(state.regs .sp).toNat) (7+steps) st out world world [] := by
    simpa only [Nat.add_zero,List.append_nil] using
      AdmittedBiosPrefix.append_until admittedPrefix (AdmittedBiosUntil.done crossed)
  have compatible := admitted_until_compatible_new transport actualReturn initial
  obtain ⟨reference,allObserved⟩ := stackPrefix.firstSpReturn crossed world
  refine ⟨r,out,steps,copied,trace,represented,code,outputValid,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,byteFrame,segments,direction,interrupt,trap,registers,allActual,cost,
    stackPrefix,admittedPrefix,actualReturn,compatible,?_⟩
  intro observedCount actual after events observed
  obtain ⟨countSame,stateSame,worldSame,eventsSame⟩ :=
    allObserved observedCount actual after events (admitted_until_erases observed)
  exact ⟨countSame,stateSame,worldSame,eventsSame,admitted_until_compatible_new transport observed initial⟩

end SectorLisp.X86.FirmwareAdmittedEvalGcTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvalGcTailDraft.eval_gc_tail_admitted_stack_budget
#print axioms SectorLisp.X86.FirmwareAdmittedEvalGcTailDraft.eval_gc_tail_admitted_first_sp_return
