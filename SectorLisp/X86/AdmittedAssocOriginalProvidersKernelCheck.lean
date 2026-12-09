import SectorLisp.X86.AssocUniformBudget
import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.AssocSemanticObservedFirstReturn

namespace SectorLisp.X86.FirmwareAdmittedAssocFirstCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Genuine native instruction construction for
finite first-binding lookup, followed by full post calibration at the actual
constructed endpoint. No machine-success, endpoint, or child-run hypothesis. -/

private theorem current_assoc_site_frame (site : AssocSite) (st : State) :
    (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st).memory=st.memory ∧
    (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st).segments=st.segments := by
  cases site <;> simp [assocSiteInstruction,assocSiteLength,FullCore.execute,execute,
    writeOperand,setReg,setFlags,setIp,scaswData,byteAluData]
  all_goals cases h : conditionHolds st.flags Condition.notEqual <;> simp [h]

private theorem current_assoc_site_sp (site : AssocSite) (st : State) (apart : site ≠ .ret) :
    (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st).regs .sp=st.regs .sp := by
  cases site <;> simp_all [assocSiteInstruction,assocSiteLength,FullCore.execute,execute,
    writeOperand,setReg,setFlags,setIp,scaswData,byteAluData] <;> try split <;> rfl

private theorem current_assoc_site_code {st : State} (code : RuntimeCodeLoaded st) (site : AssocSite) :
    RuntimeCodeLoaded (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st) := by
  intro i bound
  simpa only [(current_assoc_site_frame site st).1,(current_assoc_site_frame site st).2] using code i bound

private theorem current_assoc_site_native {st : State} (code : RuntimeCodeLoaded st) (site : AssocSite)
    (entry : st.ip=BitVec.ofNat 16 (assocSiteOffset site)) :
    RuntimeCore.Step st (FullCore.execute (assocSiteInstruction site) (assocSiteLength site) st) :=
  RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices (assoc_site_step code site entry) false⟩

private theorem current_assoc_outside {st out : State} (memory : out.memory=st.memory) :
    OutsideInterpreterWriteFrame st out := by
  intro address outside
  exact congrFun memory address

private theorem current_assoc_loop_prefix {Protected : Address → Prop} {st : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip=376) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => (st.regs .sp).toNat<(machine.regs .sp).toNat)
      4 st (assoc4 st) world world [] := by
  have c1 : RuntimeCodeLoaded (assoc1 st) := current_assoc_site_code code .head
  have c2 : RuntimeCodeLoaded (assoc2 st) := current_assoc_site_code c1 .tail
  have c3 : RuntimeCodeLoaded (assoc3 st) := current_assoc_site_code c2 .compare
  have i1 : (assoc1 st).ip=378 := by
    simp [assoc1,assocSiteInstruction,FullCore.execute,execute,readOperand,writeOperand,setReg,setIp,entry]
  have i2 : (assoc2 st).ip=380 := by
    simp [assoc2,assocSiteInstruction,FullCore.execute,execute,readOperand,writeOperand,setReg,setIp,i1]
  have i3 : (assoc3 st).ip=381 := by
    simp [assoc3,assocSiteInstruction,FullCore.execute,setIp,i2]
  have p1 : (assoc1 st).regs .sp=st.regs .sp := current_assoc_site_sp .head st (by decide)
  have p2 : (assoc2 st).regs .sp=st.regs .sp :=
    (current_assoc_site_sp .tail (assoc1 st) (by decide)).trans p1
  have p3 : (assoc3 st).regs .sp=st.regs .sp :=
    (current_assoc_site_sp .compare (assoc2 st) (by decide)).trans p2
  exact .cpu (by omega) (current_assoc_site_native code .head entry)
    (current_assoc_outside (current_assoc_site_frame .head st).1)
    (.cpu (by change ¬(st.regs .sp).toNat<((assoc1 st).regs .sp).toNat; rw [p1]; omega) (current_assoc_site_native c1 .tail i1)
      (current_assoc_outside (current_assoc_site_frame .tail (assoc1 st)).1)
      (.cpu (by change ¬(st.regs .sp).toNat<((assoc2 st).regs .sp).toNat; rw [p2]; omega) (current_assoc_site_native c2 .compare i2)
        (current_assoc_outside (current_assoc_site_frame .compare (assoc2 st)).1)
        (.cpu (by change ¬(st.regs .sp).toNat<((assoc3 st).regs .sp).toNat; rw [p3]; omega) (current_assoc_site_native c3 .branch i3)
          (current_assoc_outside (current_assoc_site_frame .branch (assoc3 st)).1) (.zero _ _))))

private theorem current_assoc_finish_first {Protected : Address → Prop} {st : State}
    (code : RuntimeCodeLoaded st) (entry : st.ip=383)
    (upper : (st.regs .sp).toNat+1<32768) (world : BiosWorld) :
    AdmittedBiosUntil Protected (fun machine => (st.regs .sp).toNat<(machine.regs .sp).toNat)
      3 st (assocFinish3 st) world world [] := by
  have c1 : RuntimeCodeLoaded (assocFinish1 st) := current_assoc_site_code code .skip
  have c2 : RuntimeCodeLoaded (assocFinish2 st) := current_assoc_site_code c1 .value
  have i1 : (assocFinish1 st).ip=385 := by
    simp [assocFinish1,assocSiteInstruction,FullCore.execute,execute,setIp,byteAluData,entry]
  have i2 : (assocFinish2 st).ip=387 := by
    simp [assocFinish2,assocSiteInstruction,FullCore.execute,execute,readOperand,writeOperand,setReg,setIp,i1]
  have p1 : (assocFinish1 st).regs .sp=st.regs .sp := current_assoc_site_sp .skip st (by decide)
  have p2 : (assocFinish2 st).regs .sp=st.regs .sp :=
    (current_assoc_site_sp .value (assocFinish1 st) (by decide)).trans p1
  have crossed : (st.regs .sp).toNat<((assocFinish3 st).regs .sp).toNat := by
    rw [(assoc_finish_result st).2.2.1]
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    omega
  exact .cpu (by omega) (current_assoc_site_native code .skip entry)
    (current_assoc_outside (current_assoc_site_frame .skip st).1)
    (.cpu (by change ¬(st.regs .sp).toNat<((assocFinish1 st).regs .sp).toNat; rw [p1]; omega) (current_assoc_site_native c1 .value i1)
      (current_assoc_outside (current_assoc_site_frame .value (assocFinish1 st)).1)
      (.cpu (by change ¬(st.regs .sp).toNat<((assocFinish2 st).regs .sp).toNat; rw [p2]; omega) (current_assoc_site_native c2 .ret i2)
        (current_assoc_outside (current_assoc_site_frame .ret (assocFinish2 st)).1) (.done crossed)))

private theorem current_assoc_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments)
    (frontier : after.regs .cx = before.regs .cx) : MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans represented.ds,represented.capacity,
    frontier.trans represented.frontier,represented.domain,represented.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using represented.encoded address car cdr cell

private theorem current_assoc_code_frame {before after : State} (loaded : RuntimeCodeLoaded before)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [memory,segments] using loaded i bound

private theorem current_assoc_branch_register (st : State) (reg : Reg) :
    (assoc4 st).regs reg = (assoc3 st).regs reg := by
  unfold assoc4
  simp only [assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute]
  split <;> rfl

private theorem current_assoc_cell_words {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) {pointer car cdr : Ptr}
    (cell : Lisp.fetch heap pointer = some (car,cdr)) :
    (PtrInHeap next car ∧ PtrInHeap next cdr) ∧
      MachineCell st (encodePtr pointer) (encodePtr car) (encodePtr cdr) := by
  cases pointer with
  | atom symbol => cases cell
  | cell address =>
    exact ⟨represented.children address car cdr cell,represented.encoded address car cdr cell⟩

private theorem current_assoc_next_pre {before after : State} {heap : Heap} {next : Nat}
    {key environment tail : Ptr} (pre : AssocPre before heap next key environment)
    (frame : AssocLoopFrame before after) (entry : after.ip = 376)
    (environmentWord : after.regs .si = encodePtr tail) : AssocPre after heap next key tail := by
  refine ⟨current_assoc_heap_frame pre.heapRep frame.memory frame.segments
      (frame.registers .cx (by decide) (by decide)),
    current_assoc_code_frame pre.code frame.memory frame.segments,entry,pre.keyBound,
    (frame.registers .ax (by decide) (by decide)).trans pre.keyWord,environmentWord,
    (frame.registers .bx (by decide) (by decide)).trans pre.bx,?_,
    frame.direction.trans pre.forward,(congrFun frame.segments .cs).trans pre.cs,
    (congrFun frame.segments .ss).trans pre.ss,?_,?_⟩
  · rw [frame.segments]
    exact pre.es
  · rw [frame.registers .sp (by decide) (by decide)]
    exact pre.stackLower
  · rw [frame.registers .sp (by decide) (by decide)]
    exact pre.stackUpper


private theorem current_assoc_count_loop_first {Protected : Address → Prop}
    {heap : Heap} {frontier : Nat} {key environment result : Ptr} {misses : Nat} {st : State}
    (run : AssemblyLisp.AssocCount heap key environment result misses)
    (pre : AssocPre st heap frontier key environment) (world : BiosWorld) :
    ∃ out, AdmittedBiosUntil Protected
      (fun machine => (st.regs .sp).toNat<(machine.regs .sp).toNat)
      (4*misses+7) st out world world [] := by
  induction run generalizing st with
  | @hit environment binding tail result environmentCell bindingCell =>
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 st).flags.zero=true := comparison.2.2.2.mpr rfl
    have frame := assoc_loop_frame st
    have ip : (assoc4 st).ip=383 := by rw [assoc_loop_ip pre.entry,zero]; rfl
    have code := current_assoc_code_frame pre.code frame.memory frame.segments
    have sp := frame.registers .sp (by decide) (by decide)
    have suffix := current_assoc_finish_first (Protected := Protected) code ip
      (by simpa only [sp] using pre.stackUpper) world
    have same : AdmittedBiosUntil Protected
        (fun machine => (st.regs .sp).toNat<(machine.regs .sp).toNat)
        3 (assoc4 st) (assocFinish3 (assoc4 st)) world world [] := by
      simpa only [sp] using suffix
    exact ⟨_,by simpa using (current_assoc_loop_prefix pre.code pre.entry world).append_until same⟩
  | @miss environment binding tail other value result misses environmentCell bindingCell different tailRun ih =>
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 st).flags.zero=false := by
      cases flag : (assoc3 st).flags.zero with
      | false => rfl
      | true => exact False.elim (different (comparison.2.2.2.mp flag))
    have frame := assoc_loop_frame st
    have ip : (assoc4 st).ip=376 := by rw [assoc_loop_ip pre.entry,zero]; rfl
    have nextEnvironment := (current_assoc_branch_register st .si).trans comparison.2.1
    have nextPre := current_assoc_next_pre pre frame ip nextEnvironment
    obtain ⟨out,suffix⟩ := ih nextPre
    have sp := frame.registers .sp (by decide) (by decide)
    have same : AdmittedBiosUntil Protected
        (fun machine => (st.regs .sp).toNat<(machine.regs .sp).toNat)
        (4*misses+7) (assoc4 st) out world world [] := by simpa only [sp] using suffix
    exact ⟨out,by simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (current_assoc_loop_prefix pre.code pre.entry world).append_until same⟩

private theorem current_assoc_enter_frame (st : State) : AssocLoopFrame st (assocEnter st) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apartDi apartSi
  cases reg <;> simp_all [assocEnter,assocSiteInstruction,FullCore.execute,execute,
    readOperand,writeOperand,setReg,setIp]

/-- Full original runtime lookup FirstReturn. Semantic lookup induction
constructs every native iteration and RET before using the existing full trace
only to calibrate heap/value/caller representation at that actual endpoint. -/
theorem admitted_runtime_assoc_semantic_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State} {limit : Nat}
    {key environment result : Ptr} (world : BiosWorld)
    (meaning : AssemblyLisp.Assoc semantic.eval.data.heap key environment result)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before)
    (entry : before.ip=374) (keyBound : PtrInHeap semantic.eval.data.next key)
    (keyWord : before.regs .ax=encodePtr key) (environmentWord : before.regs .dx=encodePtr environment)
    (bx : before.regs .bx=2) (es : before.segments .es=before.segments .ds)
    (forward : before.flags.direction=false) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (initial : Compatible before world) :
    ∃ misses out, AssemblyLisp.AssocCount semantic.eval.data.heap key environment result misses ∧
      AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        (4*misses+8) before out world world [] ∧
      AssocPost before out semantic.eval.data.heap semantic.eval.data.next result ∧
      RuntimeSpareRep semantic out limit ∧ ArchitectureCore.Steps (4*misses+8) before out ∧
      BiosExecution (4*misses+8) before out world world [] ∧ Compatible out world := by
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics meaning
  have frame := current_assoc_enter_frame before
  have entered : AssocPre (assocEnter before) semantic.eval.data.heap semantic.eval.data.next key environment := by
    refine ⟨current_assoc_heap_frame rep.runtime.evaluation.heap frame.memory frame.segments
        (frame.registers .cx (by decide) (by decide)),
      current_assoc_code_frame code frame.memory frame.segments,?_,keyBound,
      (frame.registers .ax (by decide) (by decide)).trans keyWord,?_,
      (frame.registers .bx (by decide) (by decide)).trans bx,?_,frame.direction.trans forward,
      (congrFun frame.segments .cs).trans cs,(congrFun frame.segments .ss).trans ss,?_,?_⟩
    · simp [assocEnter,assocSiteInstruction,FullCore.execute,execute,readOperand,writeOperand,setReg,setIp,entry]
    · change before.regs .dx=encodePtr environment
      exact environmentWord
    · rw [frame.segments]; exact es
    · rw [frame.registers .sp (by decide) (by decide)]; exact lower
    · rw [frame.registers .sp (by decide) (by decide)]; exact upper
  obtain ⟨out,suffix⟩ := current_assoc_count_loop_first (Protected := Protected) counted entered world
  have sp := frame.registers .sp (by decide) (by decide)
  have same : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      (4*misses+7) (assocEnter before) out world world [] := by simpa only [sp] using suffix
  have actual : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      (4*misses+8) before out world world [] := by
    simpa only [show 4*misses+7+1=4*misses+8 from by omega] using
      AdmittedBiosUntil.cpu (by omega) (current_assoc_site_native code .enter entry)
        (current_assoc_outside frame.memory) same
  have models := admitted_until_actual_models actual
  obtain ⟨referenceOut,reference,post⟩ := assoc_count_refines counted rep.runtime.evaluation.heap
    code entry keyBound keyWord environmentWord bx es forward cs ss lower upper
  have identical := ArchitectureCore.full_trace_exact reference models.2
  rw [←identical] at post
  have spare := runtime_spare_readonly_rep rep (eval_memory_assoc rep.runtime.evaluation post)
    post.memory post.segments
  exact ⟨misses,out,counted,actual,post,spare,models.2,models.1,
    admitted_until_compatible_new transport actual initial⟩

end SectorLisp.X86.FirmwareAdmittedAssocFirstCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAssocFirstCurrentDraft.admitted_runtime_assoc_semantic_first_return


namespace SectorLisp.X86.FirmwareAdmittedAssocObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. Forward calibration of the SAME actual admitted
lookup, using the existing original finite semantic Assoc theorem. The actual
count, endpoint, world and events remain universally quantified. No expected
count, chosen successful lookup, First-to-Observed or Raw-to-SAME inverse. -/
theorem admitted_runtime_assoc_semantic_observed_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit count : Nat} {key environment result : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (meaning : AssemblyLisp.Assoc semantic.eval.data.heap key environment result)
    (rep : RuntimeSpareRep semantic before limit) (code : RuntimeCodeLoaded before)
    (entry : before.ip=374) (keyBound : PtrInHeap semantic.eval.data.next key)
    (keyWord : before.regs .ax=encodePtr key)
    (environmentWord : before.regs .dx=encodePtr environment)
    (bx : before.regs .bx=2) (es : before.segments .es=before.segments .ds)
    (forward : before.flags.direction=false) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (initial : Compatible before world)
    (observed : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual world after events) :
    ∃ misses, AssemblyLisp.AssocCount semantic.eval.data.heap key environment result misses ∧
      count=4*misses+8 ∧ AssocPost before actual semantic.eval.data.heap semantic.eval.data.next result ∧
      RuntimeSpareRep semantic actual limit ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events ∧
      Compatible actual after := by
  obtain ⟨misses,counted,cost,post,represented,worldSame,eventsSame,cpu,bios⟩ :=
    runtime_assoc_semantic_observed_first_return meaning rep code entry keyBound keyWord
      environmentWord bx es forward cs ss lower upper (admitted_until_erases observed)
  exact ⟨misses,counted,cost,post,represented,worldSame,eventsSame,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

end SectorLisp.X86.FirmwareAdmittedAssocObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAssocObservedCurrentDraft.admitted_runtime_assoc_semantic_observed_first_return
