import SectorLisp.X86.ApplyPrelude
import SectorLisp.X86.PairlisRefinement
import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.X86.ApplyBodyEntry
import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.AdmittedConsTailKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.RuntimeResourceBudget


open SectorLisp.AssemblyConcrete SectorLisp.X86.FirmwareAdmittedTransportDraft

namespace SectorLisp.X86


theorem pairlis_prep_lower_frame {before : State} {limit : Nat}
    (ds : before.segments .ds=0x7c0) (entry : before.ip=348) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (pairlisPrep5 before) limit := by
  refine ⟨(pairlis_prep_register_frame before).2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply pairlis_prep_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

theorem pairlis_first_lower_frame {semantic : AssemblyLisp.EvalState} {before : State} {limit : Nat}
    (rep : EvalMemoryRep semantic before) (loaded : RuntimeCodeLoaded before) (entry : before.ip=348)
    (room : semantic.data.next+1<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (pairlisFirst before) limit := by
  have actualPrefix := pairlis_prep_lower_frame rep.heap.ds entry ss lower upper bounded floor
  have layout := pairlis_first_cons_layout rep loaded entry room bx cs ss lower upper
  exact runtime_lower_frame_trans actualPrefix (cons_runtime_lower_frame layout bounded)

theorem pairlis_second_prep_lower_frame {before : State} {limit : Nat}
    (ds : before.segments .ds=0x7c0) (entry : before.ip=358) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-2) :
    RuntimeLowerFrame before (pairlisSecond3 before) limit := by
  refine ⟨(pairlis_second_registers before).2.2.2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply pairlis_second_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

theorem pairlis_second_lower_frame {semantic : AssemblyLisp.EvalState} {before : State} {limit : Nat}
    (rep : EvalMemoryRep semantic before) (loaded : RuntimeCodeLoaded before) (entry : before.ip=358)
    (room : semantic.data.next+1<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-2) :
    RuntimeLowerFrame before (pairlisSecond before) limit := by
  have actualPrefix := pairlis_second_prep_lower_frame rep.heap.ds entry ss lower upper bounded floor
  have layout := pairlis_second_cons_layout rep loaded entry room bx cs ss lower upper
  exact runtime_lower_frame_trans actualPrefix (cons_runtime_lower_frame layout bounded)

/- The actual 23-instruction body protects the same limit through both
Cons calls. First Cons returns at SP-2; the second CALL reuses SP-4. -/
theorem pairlis_body_lower_frame {semantic : AssemblyLisp.EvalState} {before : State} {limit : Nat}
    {parameters arguments p ps q qs : Ptr} (rep : EvalMemoryRep semantic before)
    (parameterCell : Lisp.fetch semantic.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments=some (q,qs))
    (parameterWord : before.regs .di=encodePtr parameters) (argumentWord : before.regs .si=encodePtr arguments)
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before) (entry : before.ip=348)
    (room : semantic.data.next+2<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (pairlisBody before) limit := by
  have first := pairlis_first_execution rep parameterCell argumentCell parameterWord argumentWord
    forward loaded entry (by omega) bx cs ss lower upper atomicBelow
  have post := first.2.2.1
  have firstStack : ((pairlisFirst before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [post.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have nextRoom : (AssemblyLisp.alloc semantic p q).data.next+1<8192 := by
    change semantic.data.next+1+1<8192
    omega
  have firstFrame := pairlis_first_lower_frame rep loaded entry (by omega) bx cs ss lower upper bounded floor
  have secondFrame := pairlis_second_lower_frame post.representation post.code post.returned nextRoom
    (post.bx.trans bx) ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
    (by rw [firstStack]; omega) (by rw [firstStack]; omega) bounded (by rw [firstStack]; omega)
  have tail := pairlis_tail_result (pairlisSecond (pairlisFirst before))
  have tailFrame := runtime_lower_frame_readonly (limit := limit) tail.2.2.2.2.2.2.2.2.1 tail.2.2.2.2.2.2.2.2.2.1
  exact runtime_lower_frame_trans (runtime_lower_frame_trans firstFrame secondFrame) tailFrame

/-- The two dispatch instructions are read-only for every admitted TEST AF.
The entire actual binding iteration protects the common lower byte interval. -/
theorem pairlis_iteration_lower_frame {semantic : AssemblyLisp.EvalState} {before : State} {limit : Nat}
    {parameters arguments p ps q qs : Ptr} (rep : EvalMemoryRep semantic before)
    (parameterCell : Lisp.fetch semantic.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments=some (q,qs))
    (parameterWord : before.regs .di=encodePtr parameters) (argumentWord : before.regs .si=encodePtr arguments)
    (forward : before.flags.direction=false) (loaded : RuntimeCodeLoaded before) (entry : before.ip=344)
    (room : semantic.data.next+2<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) (auxiliary : Bool) :
    RuntimeLowerFrame before (pairlisIteration auxiliary before) limit := by
  have nonzero := pairlis_parameter_word_nonzero rep.heap parameterCell parameterWord
  have dispatch := pairlis_dispatch_frame auxiliary before
  have dispatchedRep := pairlis_control_eval_memory rep dispatch
  have code : RuntimeCodeLoaded (pairlisDispatch auxiliary before) := by
    intro i inside
    simpa [dispatch.memory,dispatch.segments] using loaded i inside
  have stack : (pairlisDispatch auxiliary before).regs .sp=before.regs .sp := congrFun dispatch.registers .sp
  have dispatchedAtomic : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<((pairlisDispatch auxiliary before).regs .sp).toNat-4 := by
    intro symbol car cdr defined
    rw [stack]
    exact atomicBelow symbol car cdr defined
  have body := pairlis_body_lower_frame dispatchedRep parameterCell argumentCell
    ((congrFun dispatch.registers .di).trans parameterWord) ((congrFun dispatch.registers .si).trans argumentWord)
    (dispatch.direction.trans forward) code (pairlis_nonempty_dispatch_ip entry nonzero auxiliary) room
    ((congrFun dispatch.registers .bx).trans bx) ((congrFun dispatch.segments .cs).trans cs)
    ((congrFun dispatch.segments .ss).trans ss) (by rw [stack]; exact lower) (by rw [stack]; exact upper)
    dispatchedAtomic bounded (by rw [stack]; exact floor)
  exact runtime_lower_frame_trans (runtime_lower_frame_readonly (limit := limit) dispatch.memory dispatch.segments) body

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_prep_lower_frame
#print axioms SectorLisp.X86.pairlis_first_lower_frame
#print axioms SectorLisp.X86.pairlis_second_prep_lower_frame
#print axioms SectorLisp.X86.pairlis_second_lower_frame
#print axioms SectorLisp.X86.pairlis_body_lower_frame
#print axioms SectorLisp.X86.pairlis_iteration_lower_frame

namespace SectorLisp.X86


/-- Every actual execution of the finite semantic Pairlis count protects the
same lower interval. Each binding iteration restores SP, so the floor is
constant SP-4 rather than a bound that grows with the number of bindings.
All admitted TEST AF choices are included. No actual child endpoint is given. -/
theorem pairlis_count_lower_frame {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds limit : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyLisp.EvalState) (same : semantic.data=data) {machine : State}
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di=encodePtr parameters) (argumentWord : machine.regs .si=encodePtr arguments)
    (environmentWord : machine.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction=false) (loaded : RuntimeCodeLoaded machine) (entry : machine.ip=344)
    (space : data.next+2*rounds<8192) (bx : machine.regs .bx=2)
    (cs : machine.segments .cs=0x7c0) (ss : machine.segments .ss=0x7c0)
    (lower : 516≤(machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(machine.regs .sp).toNat-4)
    (bounded : limit<32768) (floor : limit<(machine.regs .sp).toNat-4)
    {out : State} (observed : ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out) :
    RuntimeLowerFrame machine out limit := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded floor out observed
  induction run with
  | nil data arguments environment =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded floor out observed
    obtain ⟨auxiliary,equal⟩ := pairlis_dispatch_actual loaded entry observed
    subst out
    have frame := pairlis_dispatch_frame auxiliary machine
    exact runtime_lower_frame_readonly frame.memory frame.segments
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded floor out observed
    have inputParameters : Lisp.fetch semantic.data.heap parameters=some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.data.heap arguments=some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentRoom : semantic.data.next+2<8192 := by rw [same]; omega
    let nextSemantic := pairlisBindingState semantic p q environment
    have nextSame : nextSemantic.data=Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.data p q) (.cell semantic.data.next) environment = _
      rw [same]
    have nextBound : PtrInHeap nextSemantic.data.next (.cell (data.next+1)) := by
      rw [nextSame]
      change data.next+1<data.next+2
      omega
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds<8192 := by
      change data.next+2+2*rounds<8192
      omega
    have normalized : ArchitectureCore.Steps (25+AssemblyLisp.pairlisInstructionCount rounds) machine out := by
      simpa only [AssemblyLisp.pairlis_instruction_count_succ] using observed
    obtain ⟨middle,observedIteration,observedSuffix⟩ := pairlis_architecture_split
      (n := 25) (m := AssemblyLisp.pairlisInstructionCount rounds) normalized
    obtain ⟨auxiliary,equal,post⟩ := pairlis_iteration_actual_refines rep inputParameters inputArguments
      parameterWord argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss
      lower upper atomicBelow observedIteration
    have actualPrefix : RuntimeLowerFrame machine middle limit := by
      rw [equal]
      exact pairlis_iteration_lower_frame rep inputParameters inputArguments parameterWord argumentWord
        forward loaded entry currentRoom bx cs ss lower upper atomicBelow bounded floor auxiliary
    have nextEnvironmentWord : middle.regs .dx=encodePtr (.cell (data.next+1)) := by
      simpa only [same] using post.newEnvironment
    have nextLower : 516≤(middle.regs .sp).toNat := by rw [post.stack]; exact lower
    have nextUpper : (middle.regs .sp).toNat+1<32768 := by rw [post.stack]; exact upper
    have nextAtomic : ∀ symbol car cdr, nextSemantic.atomicFields symbol=some (car,cdr) →
        symbol+3<(middle.regs .sp).toNat-4 := by
      intro symbol car cdr defined
      rw [post.stack]
      exact atomicBelow symbol car cdr defined
    have nextFloor : limit<(middle.regs .sp).toNat-4 := by rw [post.stack]; exact floor
    have suffix := ih (semantic := nextSemantic) (same := nextSame) (machine := middle)
      post.representation post.parameters post.arguments nextEnvironmentWord nextBound
      (post.direction.trans forward) post.code post.entry nextSpace (post.bx.trans bx)
      ((congrFun post.segments .cs).trans cs) ((congrFun post.segments .ss).trans ss)
      nextLower nextUpper nextAtomic bounded nextFloor observedSuffix
    exact runtime_lower_frame_trans actualPrefix suffix

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_count_lower_frame


namespace SectorLisp.X86


/-- TEST/JNS is read-only; the anonymous-function setup writes only the
two-byte saved function-tail slot. This exact actualPrefix byte frame protects the
full name/spare interval for every admitted dispatch AF. -/
theorem apply_anonymous_runtime_lower_frame {before : State} {limit : Nat}
    (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-2) (auxiliary : Bool) :
    RuntimeLowerFrame before (applyAnonymousPrefix auxiliary before) limit := by
  have dispatch := apply_dispatch_frame auxiliary before
  have sourceDs := (congrFun dispatch.segments .ds).trans ds
  have sourceSs := (congrFun dispatch.segments .ss).trans ss
  have stack : (applyDispatch auxiliary before).regs .sp=before.regs .sp := congrFun dispatch.registers .sp
  have sourceLower : 518≤((applyDispatch auxiliary before).regs .sp).toNat := by rw [stack]; exact lower
  have sourceUpper : ((applyDispatch auxiliary before).regs .sp).toNat+1<32768 := by rw [stack]; exact upper
  have actualPrefix : RuntimeLowerFrame (applyDispatch auxiliary before) (applyAnonymousPrefix auxiliary before) limit := by
    refine ⟨(apply_lambda_frame (applyDispatch auxiliary before)).2.2.2.2.2.2.1,?_⟩
    intro offset inside
    apply apply_lambda_byte_frame sourceSs sourceLower sourceUpper
    apply Or.inl
    rw [sourceDs,physical_boot_toNat,stack]
    simp only [BitVec.toNat_ofNat]
    omega
  exact runtime_lower_frame_trans (runtime_lower_frame_readonly (limit := limit) dispatch.memory dispatch.segments) actualPrefix

end SectorLisp.X86



namespace SectorLisp.X86.FirmwareAdmittedPairlisDispatchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. TEST344 retains the chosen actual auxiliary;
this constructive actualPrefix does not claim to consume an arbitrary observation. -/
private theorem readonly_outside {before out : State} (memory : out.memory=before.memory) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  exact congrFun memory point

theorem admitted_pairlis_dispatch_two {Protected : Address → Prop} {ceiling : Nat}
    {st : State} (world : BiosWorld) (loaded : RuntimeCodeLoaded st) (entry : st.ip=344)
    (bounded : (st.regs .sp).toNat≤ceiling) (auxiliary : Bool) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 st (pairlisDispatch auxiliary st) world world [] ∧
    RuntimeCore.Steps 2 st (pairlisDispatch auxiliary st) := by
  have testCode : RuntimeCodeLoaded (pairlisTest auxiliary st) := loaded
  have frame := pairlis_dispatch_frame auxiliary st
  have r0 : RuntimeCore.Step st (pairlisTest auxiliary st) :=
    ⟨auxiliary,pairlis_site_step loaded .test entry auxiliary⟩
  have r1 : RuntimeCore.Step (pairlisTest auxiliary st) (pairlisDispatch auxiliary st) :=
    ⟨false,pairlis_site_step testCode .empty (pairlis_test_ip auxiliary entry) false⟩
  have outside1 : OutsideInterpreterWriteFrame (pairlisTest auxiliary st) (pairlisDispatch auxiliary st) :=
    readonly_outside frame.memory
  have a0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have a1 : ¬ceiling<((pairlisTest auxiliary st).regs .sp).toNat := a0
  exact ⟨.cpu a0 r0 (readonly_outside rfl) (.cpu a1 r1 outside1 (.zero _ _)),
    .succ r0 (.succ r1 (.zero _))⟩

end SectorLisp.X86.FirmwareAdmittedPairlisDispatchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisDispatchDraft.admitted_pairlis_dispatch_two



namespace SectorLisp.X86.FirmwareAdmittedPairlisPrepFourDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. Four actual CPU edges, ending before CALL355.
The one PUSH stores the actual DS:[BX+DI] word inside the boot segment.
No BIOS call, chosen Lisp endpoint or successful Pairlis run is assumed. -/

private theorem pairlis_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (frontier : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,frontier.trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

private theorem readonly_outside {before out : State} (memory : out.memory=before.memory) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  exact congrFun memory point

private theorem full_runtime {before out : State} (actual : FullCore.step before=some out) :
    RuntimeCore.Step before out :=
  ⟨false,ArchitectureCore.full_step_all_choices actual false⟩

private theorem push_execute_outside (before : State) (source : Operand) (length : Nat)
    (ss : before.segments .ss=0x7c0) (lower : 2≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (execute (.push source) length before) := by
  have position := word_decrement_toNat (before.regs .sp) 2 lower
  have two : (BitVec.ofNat 16 2 : Word)=2 := by decide
  rw [two] at position
  have noWrap : (before.regs .sp-2).toNat+1<65536 := by rw [position]; omega
  intro point outside
  change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
    (if source=.reg .sp then before.regs .sp-2 else readOperand before source) point=
    before.memory point
  rw [ss]
  exact FirmwareCpuWriteFrameDraft.boot_word_frame before.memory (before.regs .sp-2)
    _ noWrap point outside

theorem admitted_pairlis_prep_four {Protected : Address → Prop} {ceiling : Nat}
    {st : State} {heap : Heap} {next : Nat} (world : BiosWorld)
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip=348) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 516≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 st (pairlisPrep4 st) world world [] ∧
    RuntimeCore.Steps 4 st (pairlisPrep4 st) ∧
    MachineHeap (pairlisPrep4 st) heap next ∧
    RuntimeCodeLoaded (pairlisPrep4 st) ∧ (pairlisPrep4 st).ip=355 ∧
    (pairlisPrep4 st).regs .sp=st.regs .sp-2 := by
  have ips : (pairlisPrep1 st).ip=349 ∧ (pairlisPrep2 st).ip=351 ∧
      (pairlisPrep3 st).ip=353 ∧ (pairlisPrep4 st).ip=355 := by
    pairlis_prep_simp
    rw [entry]
    decide
  have firstHeap : MachineHeap (pairlisPrep1 st) heap next :=
    pairlis_heap_frame rep rfl rfl rfl
  have firstCode : RuntimeCodeLoaded (pairlisPrep1 st) := loaded
  have firstSp : (pairlisPrep1 st).regs .sp = st.regs .sp := by pairlis_prep_simp
  have pushLayout : StackWordLayout (pairlisPrep1 st) ((pairlisPrep1 st).regs .sp-2) :=
    stack_decrement_layout (st := pairlisPrep1 st) cs ss 2
      (by rw [firstSp]; omega) (by rw [firstSp]; exact upper)
  have secondHeap := pairlis_push_heap firstHeap pushLayout
    (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have secondCode := push_runtime_loaded firstCode pushLayout
    (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have thirdHeap : MachineHeap (pairlisPrep3 st) heap next :=
    pairlis_heap_frame secondHeap rfl rfl rfl
  have thirdCode : RuntimeCodeLoaded (pairlisPrep3 st) := secondCode
  have fourthHeap : MachineHeap (pairlisPrep4 st) heap next :=
    pairlis_heap_frame thirdHeap rfl rfl rfl
  have fourthCode : RuntimeCodeLoaded (pairlisPrep4 st) := thirdCode
  have sp := (pairlis_prep_register_frame st).1
  have decremented : ((pairlisPrep4 st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [sp,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have firstStep : FullCore.step st = some (pairlisPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .lodsw) (length := 1) loaded 348 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (pairlisPrep1 st) = some (pairlisPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))
      (length := 2) firstCode 349 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have thirdStep : FullCore.step (pairlisPrep2 st) = some (pairlisPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) secondCode 351 2 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourthStep : FullCore.step (pairlisPrep3 st) = some (pairlisPrep4 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩)))
      (length := 2) thirdCode 353 2 ips.2.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have sp2 : (pairlisPrep2 st).regs .sp=st.regs .sp-2 := by pairlis_prep_simp
  have sp3 : (pairlisPrep3 st).regs .sp=st.regs .sp-2 := by pairlis_prep_simp
  have sp4 : (pairlisPrep4 st).regs .sp=st.regs .sp-2 := sp
  have nat2 : ((pairlisPrep2 st).regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [sp2,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have nat3 : ((pairlisPrep3 st).regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [sp3,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have frame0 : OutsideInterpreterWriteFrame st (pairlisPrep1 st) := readonly_outside rfl
  have frame1 : OutsideInterpreterWriteFrame (pairlisPrep1 st) (pairlisPrep2 st) :=
    push_execute_outside _ _ _ ss (by rw [firstSp]; omega) (by rw [firstSp]; exact upper)
  have frame2 : OutsideInterpreterWriteFrame (pairlisPrep2 st) (pairlisPrep3 st) := readonly_outside rfl
  have frame3 : OutsideInterpreterWriteFrame (pairlisPrep3 st) (pairlisPrep4 st) := readonly_outside rfl
  have active0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((pairlisPrep1 st).regs .sp).toNat := by rw [firstSp]; omega
  have active2 : ¬ceiling<((pairlisPrep2 st).regs .sp).toNat := by rw [nat2]; omega
  have active3 : ¬ceiling<((pairlisPrep3 st).regs .sp).toNat := by rw [nat3]; omega
  have r0 := full_runtime firstStep
  have r1 := full_runtime secondStep
  have r2 := full_runtime thirdStep
  have r3 := full_runtime fourthStep
  exact ⟨.cpu active0 r0 frame0 (.cpu active1 r1 frame1 (.cpu active2 r2 frame2
    (.cpu active3 r3 frame3 (.zero _ _)))),
    .succ r0 (.succ r1 (.succ r2 (.succ r3 (.zero _)))),
    fourthHeap,fourthCode,ips.2.2.2,sp4⟩

end SectorLisp.X86.FirmwareAdmittedPairlisPrepFourDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisPrepFourDraft.admitted_pairlis_prep_four



namespace SectorLisp.X86.FirmwareAdmittedPairlisSecondPrepDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. Actual XCHG358/XCHG359/CALL360 saves363.
Only CALL writes memory; its two actual bytes stay inside the boot segment. -/
private theorem readonly_outside {before out : State} (memory : out.memory=before.memory) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  exact congrFun memory point

private theorem full_runtime {before out : State} (actual : FullCore.step before=some out) :
    RuntimeCore.Step before out :=
  ⟨false,ArchitectureCore.full_step_all_choices actual false⟩

private theorem call_execute_outside (before : State) (displacement : Word) (length : Nat)
    (ss : before.segments .ss=0x7c0) (lower : 2≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame before (execute (.callRelative displacement) length before) := by
  have position := word_decrement_toNat (before.regs .sp) 2 lower
  have two : (BitVec.ofNat 16 2 : Word)=2 := by decide
  rw [two] at position
  have noWrap : (before.regs .sp-2).toNat+1<65536 := by rw [position]; omega
  intro point outside
  change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
    (before.ip+BitVec.ofNat 16 length) point=before.memory point
  rw [ss]
  exact FirmwareCpuWriteFrameDraft.boot_word_frame _ _ _ noWrap point outside

theorem admitted_pairlis_second_prep_three {Protected : Address → Prop} {ceiling : Nat}
    {st : State} {heap : Heap} {next : Nat} (world : BiosWorld)
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip=358) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 514≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (pairlisSecond3 st) world world [] ∧
    RuntimeCore.Steps 3 st (pairlisSecond3 st) ∧
    RuntimeCodeLoaded (pairlisSecond3 st) ∧ (pairlisSecond3 st).ip=240 := by
  have firstHeap : MachineHeap (pairlisSecond1 st) heap next :=
    ⟨rep.ds,rep.capacity,rep.frontier,rep.domain,rep.children,rep.encoded⟩
  have secondHeap : MachineHeap (pairlisSecond2 st) heap next :=
    ⟨firstHeap.ds,firstHeap.capacity,firstHeap.frontier,firstHeap.domain,
      firstHeap.children,firstHeap.encoded⟩
  have firstCode : RuntimeCodeLoaded (pairlisSecond1 st) := loaded
  have secondCode : RuntimeCodeLoaded (pairlisSecond2 st) := firstCode
  have secondSp : (pairlisSecond2 st).regs .sp = st.regs .sp := by pairlis_second_simp
  have layout : StackWordLayout (pairlisSecond2 st) ((pairlisSecond2 st).regs .sp-2) :=
    stack_decrement_layout (st := pairlisSecond2 st) cs ss 2
      (by rw [secondSp]; exact lower) (by rw [secondSp]; exact upper)
  have thirdHeap := pairlis_call_heap secondHeap layout (BitVec.ofNat 16 65413) 3
  have thirdCode := call_runtime_loaded secondCode layout (BitVec.ofNat 16 65413) 3
  have firstIp : (pairlisSecond1 st).ip = 359 := by
    pairlis_second_simp
    rw [entry]
    rfl
  have secondIp : (pairlisSecond2 st).ip = 360 := by
    pairlis_second_simp
    rw [entry]
    rfl
  have thirdIp : (pairlisSecond3 st).ip = 240 := by
    pairlis_second_simp
    rw [entry]
    rfl
  have firstStep : FullCore.step st = some (pairlisSecond1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .di)) (length := 1) loaded 358 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (pairlisSecond1 st) = some (pairlisSecond2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .dx)) (length := 1) firstCode 359 1 firstIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have thirdStep : FullCore.step (pairlisSecond2 st) = some (pairlisSecond3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65413))) (length := 3) secondCode 360 3 secondIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have firstSp : (pairlisSecond1 st).regs .sp=st.regs .sp := by pairlis_second_simp
  have frame0 : OutsideInterpreterWriteFrame st (pairlisSecond1 st) := readonly_outside rfl
  have frame1 : OutsideInterpreterWriteFrame (pairlisSecond1 st) (pairlisSecond2 st) := readonly_outside rfl
  have frame2 : OutsideInterpreterWriteFrame (pairlisSecond2 st) (pairlisSecond3 st) :=
    call_execute_outside _ _ _ ss (by rw [secondSp]; omega) (by rw [secondSp]; exact upper)
  have a0 : ¬ceiling<(st.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have a1 : ¬ceiling<((pairlisSecond1 st).regs .sp).toNat := by rw [firstSp]; omega
  have a2 : ¬ceiling<((pairlisSecond2 st).regs .sp).toNat := by rw [secondSp]; omega
  have r0 := full_runtime firstStep
  have r1 := full_runtime secondStep
  have r2 := full_runtime thirdStep
  exact ⟨.cpu a0 r0 frame0 (.cpu a1 r1 frame1 (.cpu a2 r2 frame2 (.zero _ _))),
    .succ r0 (.succ r1 (.succ r2 (.zero _))),thirdCode,thirdIp⟩

end SectorLisp.X86.FirmwareAdmittedPairlisSecondPrepDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisSecondPrepDraft.admitted_pairlis_second_prep_three



namespace SectorLisp.X86.FirmwareAdmittedPairlisTailDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY_UNCOMPILED. The short JMP365 is a RuntimeCore instruction,
not a FullCore step. No allocated heap word is written in these three edges. -/
private theorem readonly_outside {before out : State} (memory : out.memory=before.memory) :
    OutsideInterpreterWriteFrame before out := by
  intro point outside
  exact congrFun memory point

theorem admitted_pairlis_tail_three {Protected : Address → Prop} {ceiling : Nat}
    {st : State} (world : BiosWorld) (loaded : RuntimeCodeLoaded st) (entry : st.ip=363)
    (upper : (st.regs .sp).toNat+1<32768)
    (bounded : (st.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 st (pairlisTail3 st) world world [] ∧ RuntimeCore.Steps 3 st (pairlisTail3 st) ∧
    RuntimeCodeLoaded (pairlisTail3 st) ∧ (pairlisTail3 st).ip=344 ∧
    (pairlisTail3 st).regs .sp=st.regs .sp+2 := by
  have firstCode : RuntimeCodeLoaded (pairlisTail1 st) := loaded
  have secondCode : RuntimeCodeLoaded (pairlisTail2 st) := firstCode
  have ips : (pairlisTail1 st).ip=364 ∧ (pairlisTail2 st).ip=365 := by
    pairlis_tail_simp
    rw [entry]
    decide
  have r0 : RuntimeCore.Step st (pairlisTail1 st) :=
    ⟨false,pairlis_site_step loaded .newEnvironment entry false⟩
  have r1 : RuntimeCore.Step (pairlisTail1 st) (pairlisTail2 st) :=
    ⟨false,pairlis_site_step firstCode .restoreTail ips.1 false⟩
  have r2 : RuntimeCore.Step (pairlisTail2 st) (pairlisTail3 st) :=
    ⟨false,pairlis_site_step secondCode .repeat ips.2 false⟩
  have sp1 : (pairlisTail1 st).regs .sp=st.regs .sp := by pairlis_tail_simp
  have sp2 : (pairlisTail2 st).regs .sp=st.regs .sp+2 := by pairlis_tail_simp
  have nat2 : ((pairlisTail2 st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    rw [sp2]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  have a0 : ¬ceiling<(st.regs .sp).toNat := by omega
  have a1 : ¬ceiling<((pairlisTail1 st).regs .sp).toNat := by rw [sp1]; omega
  have a2 : ¬ceiling<((pairlisTail2 st).regs .sp).toNat := by rw [nat2]; omega
  have result := pairlis_tail_result st
  have finalCode : RuntimeCodeLoaded (pairlisTail3 st) := by
    unfold RuntimeCodeLoaded
    rw [result.2.2.2.2.2.2.2.2.1,result.2.2.2.2.2.2.2.2.2.1]
    exact loaded
  have finalIp : (pairlisTail3 st).ip=344 := by pairlis_tail_simp; rw [entry]; decide
  exact ⟨.cpu a0 r0 (readonly_outside rfl) (.cpu a1 r1 (readonly_outside rfl)
    (.cpu a2 r2 (readonly_outside rfl) (.zero _ _))),
    .succ r0 (.succ r1 (.succ r2 (.zero _))),finalCode,finalIp,result.2.2.2.2.2.1⟩

end SectorLisp.X86.FirmwareAdmittedPairlisTailDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisTailDraft.admitted_pairlis_tail_three



namespace SectorLisp.X86.FirmwareAdmittedAnonymousDispatchFrameDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY / UNCOMPILED. Actual TEST334/JNS336 retain the chosen AF;
PUSH341 writes only its intrinsic boot-segment word. No semantic branch,
successful continuation, endpoint or external write-frame is assumed. -/
theorem admitted_apply_dispatch_two_prefix {Protected : Address → Prop}
    {before : State} {ceiling : Nat} (auxiliary : Bool)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      2 before (applyDispatch auxiliary before) world world [] ∧
    RuntimeCore.Steps 2 before (applyDispatch auxiliary before) ∧
    RuntimeCodeLoaded (applyDispatch auxiliary before) ∧
    PairlisControlFrame before (applyDispatch auxiliary before) ∧
    (applyDispatch auxiliary before).ip=
      if (applyTest auxiliary before).flags.sign then BitVec.ofNat 16 338
      else BitVec.ofNat 16 251 := by
  have testEntry : before.ip=BitVec.ofNat 16 (applyDispatchSiteOffset .test) :=
    entry.trans (by decide)
  have test : RuntimeCore.Step before (applyTest auxiliary before) :=
    ⟨auxiliary,apply_dispatch_site_step code .test testEntry auxiliary⟩
  have testFrame := eval_atom_test_frame auxiliary before
  have testCode : RuntimeCodeLoaded (applyTest auxiliary before) := code
  have branchEntry : (applyTest auxiliary before).ip=
      BitVec.ofNat 16 (applyDispatchSiteOffset .branch) := apply_test_ip auxiliary entry
  have branch : RuntimeCore.Step (applyTest auxiliary before) (applyDispatch auxiliary before) :=
    ⟨false,apply_dispatch_site_step testCode .branch branchEntry false⟩
  have frame := apply_dispatch_frame auxiliary before
  have testOutside : OutsideInterpreterWriteFrame before (applyTest auxiliary before) := by
    intro point outsidePoint
    exact congrFun testFrame.memory point
  have branchOutside : OutsideInterpreterWriteFrame (applyTest auxiliary before)
      (applyDispatch auxiliary before) := by
    intro point outsidePoint
    exact congrFun (frame.memory.trans testFrame.memory.symm) point
  have activeTest : ¬ceiling<((applyTest auxiliary before).regs .sp).toNat := by
    change ¬ceiling<((evalAtomTest auxiliary before).regs .sp).toNat
    rw [congrFun testFrame.registers .sp]
    omega
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      2 before (applyDispatch auxiliary before) world world [] :=
    .cpu (by omega) test testOutside
      (.cpu activeTest branch branchOutside (.zero _ _))
  have finalCode : RuntimeCodeLoaded (applyDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨actualPrefix,.succ test (.succ branch (.zero _)),finalCode,frame,
    apply_dispatch_ip auxiliary entry⟩

theorem anonymous_push341_intrinsic_outside {before : State}
    (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768) :
    OutsideInterpreterWriteFrame (applyLambda2 before) (applyLambda3 before) := by
  have stack : (applyLambda2 before).regs .sp=before.regs .sp := by apply_lambda_simp
  have offsetNat : ((applyLambda2 before).regs .sp-2).toNat=(before.regs .sp).toNat-2 := by
    rw [stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have boot : (applyLambda2 before).segments .ss=0x7c0 := ss
  have actual := store_word_outside (applyLambda2 before) .ss boot
    ((applyLambda2 before).regs .sp-2) ((applyLambda2 before).regs .di)
    (by rw [offsetNat]; omega)
  intro point outsidePoint
  exact actual point outsidePoint

end SectorLisp.X86.FirmwareAdmittedAnonymousDispatchFrameDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousDispatchFrameDraft.admitted_apply_dispatch_two_prefix
#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousDispatchFrameDraft.anonymous_push341_intrinsic_outside


namespace SectorLisp.X86.FirmwareAdmittedFixedRuntimeCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host requires real CPUChoicesHead81
and TraceCut. General-count actualPrefix inversion follows the SEALED FullCoreV2
shape, avoiding direct dependent elimination at a fixed successor count. -/
inductive FixedRuntimeSteps : Nat → State → State → Prop where
  | zero (before : State) : FixedRuntimeSteps 0 before before
  | succ {n : Nat} {before middle out : State} :
      (∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some middle) →
      FixedRuntimeSteps n middle out → FixedRuntimeSteps (n+1) before out

private theorem fixed_prefix_head {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before expected out : State} {world after : BiosWorld} {events : List BiosEvent}
    (instruction : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some expected)
    (positive : 0<count)
    (guarded : AdmittedBiosPrefix Protected halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧ ¬halt before ∧
      AdmittedBiosPrefix Protected halt remaining expected out world after events := by
  have original := instruction false
  cases recognized : RuntimeCore.decode (fetch before) with
  | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at original
  | some pair =>
    rcases pair with ⟨operation,length⟩
    cases guarded with
    | zero before world => omega
    | cpu active first frame tail =>
      obtain ⟨auxiliary,transition⟩ := first
      have same := Option.some.inj (transition.symm.trans (instruction auxiliary))
      rw [same] at tail
      exact ⟨_,rfl,active,tail⟩
    | service active call tail =>
      cases call with
      | run layout decoded valid body service vectorMatches abi frame =>
        have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
        cases same

private theorem fixed_until_head {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before expected out : State} {world after : BiosWorld} {events : List BiosEvent}
    (instruction : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary before=some expected)
    (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining, count=remaining+1 ∧ OutsideInterpreterWriteFrame before expected ∧
      AdmittedBiosUntil Protected halt remaining expected out world after events := by
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head instruction active run
  exact ⟨remaining,cost,frame,tail⟩

theorem admitted_fixed_runtime_prefix_suffix {Protected : Address → Prop} {halt : State → Prop}
    {n count : Nat} {before middle actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (fixed : FixedRuntimeSteps n before middle)
    (guarded : AdmittedBiosPrefix Protected halt n before middle world world [])
    (run : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=n+remaining ∧
      AdmittedBiosUntil Protected halt remaining middle actual world after events := by
  revert count actual world after events
  induction fixed with
  | zero before =>
    intro count actual world after events guarded run
    exact ⟨count,by omega,run⟩
  | @succ n before first middle instruction tail ih =>
    intro count actual world after events guarded run
    obtain ⟨prefixCount,prefixCost,active,actualPrefix⟩ :=
      fixed_prefix_head instruction (by omega) guarded
    have prefixCountEq : prefixCount=n := by omega
    subst prefixCount
    obtain ⟨countTail,headCost,actualFrame,suffix⟩ := fixed_until_head instruction active run
    obtain ⟨remaining,tailCost,last⟩ := ih actualPrefix suffix
    exact ⟨remaining,by omega,last⟩

theorem FixedRuntimeSteps.of_full_core {n : Nat} {before out : State}
    (full : FullCore.Steps n before out) : FixedRuntimeSteps n before out := by
  induction full with
  | zero before => exact .zero before
  | succ instruction tail ih =>
    exact .succ (fun auxiliary => ArchitectureCore.full_step_all_choices instruction auxiliary) ih

theorem FixedRuntimeSteps.append {n m : Nat} {before middle out : State}
    (first : FixedRuntimeSteps n before middle) (second : FixedRuntimeSteps m middle out) :
    FixedRuntimeSteps (n+m) before out := by
  induction first with
  | zero before => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      FixedRuntimeSteps.succ instruction (ih second)

end SectorLisp.X86.FirmwareAdmittedFixedRuntimeCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedFixedRuntimeCurrentDraft.admitted_fixed_runtime_prefix_suffix
#print axioms SectorLisp.X86.FirmwareAdmittedFixedRuntimeCurrentDraft.FixedRuntimeSteps.of_full_core
#print axioms SectorLisp.X86.FirmwareAdmittedFixedRuntimeCurrentDraft.FixedRuntimeSteps.append



namespace SectorLisp.X86.FirmwareAdmittedAnonymousBodyResourceDraft

/- SOURCE_ONLY / UNCOMPILED. Local resource composition consumes the actual
setup and finite Pairlis posts produced by earlier prefixes. Those posts are
not extra hypotheses of the original anonymous goal. Current heap reads
supply the body expression, environment, whole spare and unchanged caller SP. -/
theorem runtime_anonymous_actual_body_entry_resources
    {input : AssemblyConcrete.RuntimeEvalState} {before start middle : State}
    {limit bodyReserve address : Nat}
    {functionTail parameters arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (source : ApplyAnonymousPost input.eval before start functionTail parameters (runtimeNames input) input.finish)
    (bindingPost : PairlisRunPost input.eval start middle data extended)
    (currentSpare : RuntimeSpareRep (runtimePairlis input data) middle limit)
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest)) :
    ApplyBodyEntryPost input.eval before (evCadr3 middle) data functionTail parameters extended bodyTail body
      (runtimeNames input) input.finish ∧
    RuntimeSpareRep (runtimePairlis input data) (evCadr3 middle) limit ∧
    RuntimeEvalEntry (runtimePairlis input data) (evCadr3 middle) limit bodyReserve body extended ∧
    RuntimeRecursiveInvariant (runtimePairlis input data) ∧ (evCadr3 middle).regs .sp=before.regs .sp := by
  have minimum : 16≤max 16 bodyReserve := Nat.le_max_left _ _
  have covered : 6≤max 16 bodyReserve := by omega
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have startNat : (start.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [source.stack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have savedWord : loadWord middle .ss (middle.regs .sp)=encodePtr functionTail := by
    rw [bindingPost.stack]
    exact (bindingPost.callerWords (start.regs .sp) (Nat.le_refl _)
      (by rw [startNat]; have upper := parent.room.upper; omega)).trans source.savedTail
  have bx : middle.regs .bx=2 := bindingPost.bx.trans (source.bx.trans parent.bx)
  have bodyPost := (evcadr_execution currentSpare.runtime.evaluation bindingPost.code bindingPost.continuation bx
    savedWord currentTail currentBody).2.1
  have spare := runtime_spare_readonly_rep currentSpare bodyPost.representation bodyPost.memory bodyPost.segments
  have symbols : SymbolTableRep (evCadr3 middle) (runtimeNames input) input.finish :=
    symbol_scan_to_table spare.runtime.symbols
  have setup : ApplyBodyEntryPost input.eval before (evCadr3 middle) data functionTail parameters extended bodyTail body
      (runtimeNames input) input.finish := ⟨start,source,middle,bindingPost,bodyPost,symbols⟩
  obtain ⟨rep,loaded,entry,expression,bodyBound,environmentWord,environmentBound,stack,bxFrame,
    segments,direction,interrupt,trap,table,caller⟩ := apply_body_entry_contract setup
  have stackWord : (evCadr3 middle).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by simpa using stack
  have room := runtime_stack_room_child (output := runtimePairlis input data) (offset := 0)
    (childReserve := bodyReserve) parent.room (by simpa using Nat.le_max_right 16 bodyReserve) stackWord rfl
  have common : RuntimeCallPre (runtimePairlis input data) (evCadr3 middle) limit bodyReserve extended :=
    ⟨spare,loaded,(congrFun segments .cs).trans parent.cs,(congrFun segments .ss).trans parent.ss,
      (congrFun segments .es).trans parent.es,bxFrame.trans parent.bx,direction.trans parent.direction,
      room,environmentWord,environmentBound⟩
  have middleInvariant := (runtime_pairlis_recursive_invariant parent invariant source.parametersBound bindings).1
  exact ⟨setup,spare,⟨common,entry,expression,bodyBound⟩,middleInvariant,stack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousBodyResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousBodyResourceDraft.runtime_anonymous_actual_body_entry_resources



namespace SectorLisp.X86.FirmwareAdmittedAnonymousPrepResourceDraft

/- SOURCE_ONLY / UNCOMPILED. Pure resources of the actual six-instruction
anonymous setup. No observed trace or child completion is an input, and the
returned architecture proof is not lifted backwards into admission. -/
theorem runtime_anonymous_actual_pairlis_entry_resources
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit reserve address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment : Ptr}
    (auxiliary : Bool)
    (parent : RuntimeApplyEntry semantic before limit reserve (.cell address) arguments environment)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (covered : 6≤reserve) :
    ApplyAnonymousPost semantic.eval before (applyAnonymousPrefix auxiliary before)
      functionTail parameters (runtimeNames semantic) semantic.finish ∧
    RuntimeSpareRep semantic (applyAnonymousPrefix auxiliary before) limit ∧
    RuntimeCallPre semantic (applyAnonymousPrefix auxiliary before) limit 4 environment ∧
    ArchitectureCore.Steps 6 before (applyAnonymousPrefix auxiliary before) ∧
    (applyAnonymousPrefix auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have table : SymbolTableRep before (runtimeNames semantic) semantic.finish :=
    symbol_scan_to_table parent.representation.runtime.symbols
  have ordered := parent.representation.spare.ordered
  have separate : semantic.finish≤(before.regs .sp).toNat-6 := by omega
  have complete := apply_anonymous_execution parent.representation.runtime.evaluation
    functionCell tailCell parent.functionWord parent.code parent.entry parent.bx parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2 table separate auxiliary
  have post := complete.2.1
  have lowerFrame := apply_anonymous_runtime_lower_frame parent.representation.runtime.evaluation.heap.ds
    parent.ss floor.1 parent.room.upper parent.representation.spare.bounded
    (by have f := floor.2.1; omega) auxiliary
  have represented := runtime_lower_frame_rep (output := semantic) parent.representation
    post.representation rfl rfl lowerFrame
  have stack : (applyAnonymousPrefix auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 := by
    simpa using post.stack
  have room := runtime_stack_room_child (output := semantic) (offset := 2) (childReserve := 4)
    parent.room (by simpa using covered) stack rfl
  have common := runtime_call_pre_control_frame parent.toRuntimeCallPre represented room post.code
    post.segments post.bx post.direction post.environment
  exact ⟨post,represented,common,complete.1,stack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousPrepResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousPrepResourceDraft.runtime_anonymous_actual_pairlis_entry_resources



namespace SectorLisp.X86.FirmwareAdmittedAnonymousBodyReadPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Actual POP404/CDR405/CAR407 consume the saved
word and current RAM. A stage bound on SP+2 is derived from the original
anonymous parent after Pairlis; no desired DI/AX/body or frame is assumed. -/
theorem admitted_anonymous_body_three_prefix {Protected : Address → Prop}
    {before : State} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=404)
    (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evCadr3 before) world world [] ∧
    FullCore.Steps 3 before (evCadr3 before) ∧ RuntimeCore.Steps 3 before (evCadr3 before) ∧
    RuntimeCodeLoaded (evCadr3 before) ∧ (evCadr3 before).ip=409 ∧
    (evCadr3 before).regs .sp=before.regs .sp+2 ∧ (evCadr3 before).memory=before.memory := by
  obtain ⟨full,architecture,finalIp,finalCode,allActual⟩ := evcadr_steps code entry
  have code1 : RuntimeCodeLoaded (evCadr1 before) := code
  have code2 : RuntimeCodeLoaded (evCadr2 before) := code1
  have ip1 : (evCadr1 before).ip=405 := by evcadr_simp; rw [entry]; rfl
  have ip2 : (evCadr2 before).ip=407 := by evcadr_simp; rw [entry]; rfl
  have s0 : FullCore.step before=some (evCadr1 before) := evcadr_site_step code .restore entry
  have s1 : FullCore.step (evCadr1 before)=some (evCadr2 before) := evcadr_site_step code1 .tail ip1
  have s2 : FullCore.step (evCadr2 before)=some (evCadr3 before) := evcadr_site_step code2 .body ip2
  have r0 : RuntimeCore.Step before (evCadr1 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s0 false⟩
  have r1 : RuntimeCore.Step (evCadr1 before) (evCadr2 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s1 false⟩
  have r2 : RuntimeCore.Step (evCadr2 before) (evCadr3 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s2 false⟩
  have outside0 : OutsideInterpreterWriteFrame before (evCadr1 before) := by
    intro point outsidePoint
    rfl
  have outside1 : OutsideInterpreterWriteFrame (evCadr1 before) (evCadr2 before) := by
    intro point outsidePoint
    rfl
  have outside2 : OutsideInterpreterWriteFrame (evCadr2 before) (evCadr3 before) := by
    intro point outsidePoint
    rfl
  have sp1 : (evCadr1 before).regs .sp=before.regs .sp+2 := by evcadr_simp
  have sp2 : (evCadr2 before).regs .sp=before.regs .sp+2 := by evcadr_simp
  have two : (2 : Word).toNat=2 := by decide
  have addNat : (before.regs .sp+2).toNat=(before.regs .sp).toNat+2 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,two]
    omega
  have active1 : ¬ceiling<((evCadr1 before).regs .sp).toNat := by rw [sp1,addNat]; omega
  have active2 : ¬ceiling<((evCadr2 before).regs .sp).toNat := by rw [sp2,addNat]; omega
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evCadr3 before) world world [] :=
    .cpu (by omega) r0 outside0 (.cpu active1 r1 outside1 (.cpu active2 r2 outside2 (.zero _ _)))
  exact ⟨actualPrefix,full,.succ r0 (.succ r1 (.succ r2 (.zero _))),finalCode,finalIp,
    (evcadr_result before).2.2.1,rfl⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousBodyReadPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousBodyReadPrefixDraft.admitted_anonymous_body_three_prefix


namespace SectorLisp.X86.FirmwareAdmittedPairlisBodyFixedDraft

open FirmwareAdmittedFixedRuntimeCurrentDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Actual public Full11 and Full9 are
lifted only to all-choice CPU certificates, not to admission. The Runtime-only
JMP365 is certified directly for every auxiliary. All original fetch/capacity/
atomic/stack conditions remain; there is no supplied successful endpoint. -/
theorem pairlis_body_twenty_three_fixed_runtime {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    FixedRuntimeSteps 23 st (pairlisBody st) := by
  have first := pairlis_first_execution rep parameterCell argumentCell parameterWord argumentWord
    forward loaded entry (by omega) bx cs ss lower upper atomicBelow
  have firstPost := first.2.2.1
  have firstStack : ((pairlisFirst st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [firstPost.stack,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have bindingBound : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next (.cell semantic.data.next) := by
    change semantic.data.next < semantic.data.next+1
    omega
  have environmentBound' : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next environment :=
    ptrInHeap_mono (by change semantic.data.next ≤ semantic.data.next+1; omega) environmentBound
  have firstRoom : (AssemblyLisp.alloc semantic p q).data.next+1 < 8192 := by
    change semantic.data.next+1+1 < 8192
    omega
  have firstLower : 514 ≤ ((pairlisFirst st).regs .sp).toNat := by rw [firstStack]; omega
  have firstUpper : ((pairlisFirst st).regs .sp).toNat+1 < 32768 := by rw [firstStack]; omega
  have firstAtomic : ∀ symbol car cdr,
      (AssemblyLisp.alloc semantic p q).atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisFirst st).regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have below := atomicBelow symbol car cdr defined
    rw [firstStack]
    omega
  have second := pairlis_second_cons_execution firstPost.representation firstPost.binding
    (firstPost.environment.trans environmentWord) bindingBound environmentBound'
    firstPost.code firstPost.returned firstRoom (firstPost.bx.trans bx)
    ((congrFun firstPost.segments .cs).trans cs) ((congrFun firstPost.segments .ss).trans ss)
    firstLower firstUpper firstAtomic
  have secondPost := second.2.2.1
  let tailStart := pairlisSecond (pairlisFirst st)
  have firstCode : RuntimeCodeLoaded (pairlisTail1 tailStart) := secondPost.code
  have secondCode : RuntimeCodeLoaded (pairlisTail2 tailStart) := firstCode
  have tailEntry : tailStart.ip=363 := secondPost.returned
  have ips : (pairlisTail1 tailStart).ip=364 ∧ (pairlisTail2 tailStart).ip=365 := by
    pairlis_tail_simp
    rw [tailEntry]
    decide
  have tailFixed : FixedRuntimeSteps 3 tailStart (pairlisTail3 tailStart) :=
    .succ (fun auxiliary => pairlis_site_step secondPost.code .newEnvironment secondPost.returned auxiliary)
      (.succ (fun auxiliary => pairlis_site_step firstCode .restoreTail ips.1 auxiliary)
        (.succ (fun auxiliary => pairlis_site_step secondCode .repeat ips.2 auxiliary) (.zero _)))
  have firstFixed := FixedRuntimeSteps.of_full_core first.1
  have secondFixed := FixedRuntimeSteps.of_full_core second.1
  simpa only [pairlisBody,tailStart] using (firstFixed.append secondFixed).append tailFixed

end SectorLisp.X86.FirmwareAdmittedPairlisBodyFixedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisBodyFixedDraft.pairlis_body_twenty_three_fixed_runtime


namespace SectorLisp.X86.FirmwareAdmittedPairlisFirstElevenDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host requires the actual prep-four
component, PairlisFirstCons, ContextualCpuFrameKernelCheck, sealed ConsTail,
ChildPrefix and PrefixAppend. Cons6 is reused, never copied or assumed. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_first_eleven {Protected : Address → Prop} {ceiling : Nat}
    {semantic : AssemblyLisp.EvalState} {st : State} {rounds : Nat}
    {parameters arguments p ps q qs : Ptr} (world : BiosWorld)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (entry : st.ip=348)
    (space : semantic.data.next+2*(rounds+1)<8192)
    (parameterCell : Lisp.fetch semantic.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments=some (q,qs))
    (parameterWord : st.regs .di=encodePtr parameters)
    (argumentWord : st.regs .si=encodePtr arguments) (forward : st.flags.direction=false)
    (bx : st.regs .bx=2) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 516≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol=some (car,cdr) →
      symbol+3<(st.regs .sp).toNat-4) :
    AdmittedBiosPrefix Protected (fun out => ceiling<(out.regs .sp).toNat)
      11 st (pairlisFirst st) world world [] ∧
    RuntimeCore.Steps 11 st (pairlisFirst st) ∧
    FullCore.Steps 11 st (pairlisFirst st) ∧
    PairlisFirstPost semantic st (pairlisFirst st) p q ps qs := by
  obtain ⟨firstFour,runtimeFour,heapFour,codeFour,ipFour,spFour⟩ :=
    FirmwareAdmittedPairlisPrepFourDraft.admitted_pairlis_prep_four
      (Protected:=Protected) (ceiling:=ceiling) world rep.heap loaded entry cs ss lower upper bounded
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  have spNatFour : ((pairlisPrep4 st).regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [spFour,two]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have noWrap : ((pairlisPrep4 st).regs .sp-2).toNat+1<65536 := by
    rw [two,word_decrement_toNat ((pairlisPrep4 st).regs .sp) 2 (by rw [spNatFour]; omega)]
    rw [spNatFour]
    omega
  have callStep : RuntimeCore.Step (pairlisPrep4 st) (pairlisPrep5 st) :=
    ⟨false,pairlis_site_step codeFour .firstCons ipFour false⟩
  have callFrame : OutsideInterpreterWriteFrame (pairlisPrep4 st) (pairlisPrep5 st) := by
    intro point outside
    change write16 (pairlisPrep4 st).memory
      (physical ((pairlisPrep4 st).segments .ss) ((pairlisPrep4 st).regs .sp-2))
      ((pairlisPrep4 st).ip+BitVec.ofNat 16 3) point=(pairlisPrep4 st).memory point
    have stackSegment : (pairlisPrep4 st).segments .ss=0x7c0 := by pairlis_prep_simp; exact ss
    rw [stackSegment]
    exact FirmwareCpuWriteFrameDraft.boot_word_frame _ _ _ noWrap point outside
  have callPrefix : AdmittedBiosPrefix Protected (fun out => ceiling<(out.regs .sp).toNat)
      1 (pairlisPrep4 st) (pairlisPrep5 st) world world [] :=
    .cpu (by rw [spNatFour]; omega) callStep callFrame (.zero _ _)
  have prepFive : AdmittedBiosPrefix Protected (fun out => ceiling<(out.regs .sp).toNat)
      5 st (pairlisPrep5 st) world world [] := by
    simpa only [List.nil_append] using firstFour.append_prefix callPrefix
  have room : semantic.data.next+1<8192 := by omega
  have prep := pairlis_prep_execution rep.heap loaded entry cs ss lower upper
  have layout := pairlis_first_cons_layout rep loaded entry room bx cs ss lower upper
  have consRun := FirmwareAdmittedConsTailDraft.cons_six_admitted_first_return
    (Protected:=Protected) layout prep.2.2.1 prep.2.2.2 world
  have childSp := pairlis_prep_stack_nat (st:=st) (by omega)
  have consPrefix : AdmittedBiosPrefix Protected (fun out => ceiling<(out.regs .sp).toNat)
      6 (pairlisPrep5 st) (cons6 (pairlisPrep5 st)) world world [] :=
    admitted_child_until_parent_prefix (by intro out crossed; rw [childSp]; omega) consRun.1
  have whole : AdmittedBiosPrefix Protected (fun out => ceiling<(out.regs .sp).toNat)
      11 st (pairlisFirst st) world world [] := by
    simpa only [List.nil_append,pairlisFirst] using prepFive.append_prefix consPrefix
  have pure := pairlis_first_execution rep parameterCell argumentCell parameterWord argumentWord
    forward loaded entry room bx cs ss lower upper atomicBelow
  exact ⟨whole,runtime_append (runtime_append runtimeFour (.succ callStep (.zero _)))
    consRun.2.2.1,pure.1,pure.2.2.1⟩

end SectorLisp.X86.FirmwareAdmittedPairlisFirstElevenDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisFirstElevenDraft.admitted_pairlis_first_eleven


namespace SectorLisp.X86.FirmwareAdmittedPairlisSecondNineDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host needs the actual second-prep3,
PairlisSecondCons, sealed ConsTail/ChildPrefix/PrefixAppend. Actual Cons6
is constructed from layout and then reused at the same parent guard. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_second_nine {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {semantic : AssemblyLisp.EvalState} {st : State}
    {binding environment : Ptr} (rep : EvalMemoryRep semantic st)
    (bindingWord : st.regs .ax = encodePtr binding)
    (environmentWord : st.regs .dx = encodePtr environment)
    (bindingBound : PtrInHeap semantic.data.next binding)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 358)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      9 st (pairlisSecond st) world world [] ∧ RuntimeCore.Steps 9 st (pairlisSecond st) ∧
    PairlisSecondPost semantic st (pairlisSecond st) binding environment := by
  obtain ⟨prepPrefix,prepRuntime,prepCode,prepIp⟩ := FirmwareAdmittedPairlisSecondPrepDraft.admitted_pairlis_second_prep_three world
    rep.heap loaded entry cs ss lower upper bounded
  have layout := pairlis_second_cons_layout rep loaded entry room bx cs ss lower upper
  have prepSp := (pairlis_second_registers st).2.2.2.2.2.1
  have prepBound : ((pairlisSecond3 st).regs .sp).toNat≤ceiling := by
    rw [prepSp,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    rw [word_decrement_toNat (st.regs .sp) 2 (by omega)]
    omega
  have consRun := FirmwareAdmittedConsTailDraft.cons_six_admitted_first_return
    (Protected:=Protected) layout prepCode prepIp world
  have consPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      6 (pairlisSecond3 st) (cons6 (pairlisSecond3 st)) world world [] :=
    admitted_child_until_parent_prefix (by intro current crossed; omega) consRun.1
  have consRuntime := consRun.2.2.1
  have combined : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      9 st (pairlisSecond st) world world [] := by
    simpa only [List.nil_append,pairlisSecond] using prepPrefix.append_prefix consPrefix
  have runtime : RuntimeCore.Steps 9 st (pairlisSecond st) := runtime_append prepRuntime consRuntime
  have post := (pairlis_second_cons_execution rep bindingWord environmentWord bindingBound
    environmentBound loaded entry room bx cs ss lower upper atomicBelow).2.2.1
  exact ⟨combined,runtime,post⟩

end SectorLisp.X86.FirmwareAdmittedPairlisSecondNineDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisSecondNineDraft.admitted_pairlis_second_nine


namespace SectorLisp.X86.FirmwareAdmittedPairlisObservedDispatchDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host needs actual CPUChoicesHead81,
PairlisMachine and the current genuine dispatcher2. The actual first TEST
auxiliary is extracted from SAME observation, then reused to build Prefix2.
No constructive-false trace is identified with the arbitrary observation. -/
theorem admitted_pairlis_observed_dispatch_two {Protected : Address → Prop} {ceiling : Nat}
    {st actual : State} {world after : BiosWorld} {events : List BiosEvent} {count : Nat}
    (loaded : RuntimeCodeLoaded st) (entry : st.ip=344)
    (bounded : (st.regs .sp).toNat≤ceiling)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count st actual world after events) :
    ∃ auxiliary remaining,
      count=2+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        2 st (pairlisDispatch auxiliary st) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (pairlisDispatch auxiliary st) actual world after events ∧
      RuntimeCore.Steps 2 st (pairlisDispatch auxiliary st) ∧
      PairlisControlFrame st (pairlisDispatch auxiliary st) := by
  obtain ⟨auxiliary,firstRemaining,firstCount,firstFrame,firstTail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
      (fun auxiliary => pairlis_site_step loaded .test entry auxiliary)
      (Nat.not_lt_of_ge bounded) observed
  have testCode : RuntimeCodeLoaded (pairlisTest auxiliary st) := loaded
  have testActive : ¬ceiling<((pairlisTest auxiliary st).regs .sp).toNat :=
    Nat.not_lt_of_ge bounded
  have secondInstruction : ∀ choice, RuntimeCore.stepWithAuxiliary choice (pairlisTest auxiliary st)=
      some (pairlisDispatch auxiliary st) := by
    intro choice
    exact pairlis_site_step testCode .empty (pairlis_test_ip auxiliary entry) choice
  obtain ⟨secondAuxiliary,remaining,secondCount,secondFrame,secondTail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
      secondInstruction testActive firstTail
  obtain ⟨actualPrefix,runtime⟩ :=
    FirmwareAdmittedPairlisDispatchDraft.admitted_pairlis_dispatch_two world loaded entry bounded auxiliary
  exact ⟨auxiliary,remaining,by omega,actualPrefix,secondTail,runtime,pairlis_dispatch_frame auxiliary st⟩

end SectorLisp.X86.FirmwareAdmittedPairlisObservedDispatchDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisObservedDispatchDraft.admitted_pairlis_observed_dispatch_two


namespace SectorLisp.X86.FirmwareAdmittedAnonymousLambdaPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies the actual PUSH341
intrinsic frame leaf. Four typed FullCore certificates and adjacent frames
construct admission; the public execution lemma supplies pure heap/code facts. -/
theorem admitted_anonymous_lambda_four_prefix {Protected : Address → Prop}
    {before : State} {heap : Heap} {next ceiling : Nat}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=338) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      4 before (applyLambda4 before) world world [] ∧
    FullCore.Steps 4 before (applyLambda4 before) ∧
    RuntimeCore.Steps 4 before (applyLambda4 before) ∧
    MachineHeap (applyLambda4 before) heap next ∧ RuntimeCodeLoaded (applyLambda4 before) ∧
    (applyLambda4 before).ip=344 ∧ (applyLambda4 before).regs .sp=before.regs .sp-2 := by
  obtain ⟨full,architecture,finalHeap,finalCode,finalIp,allActual⟩ :=
    apply_lambda_execution rep code entry cs ss lower upper
  have code1 : RuntimeCodeLoaded (applyLambda1 before) := code
  have code2 : RuntimeCodeLoaded (applyLambda2 before) := code1
  have sp1 : (applyLambda1 before).regs .sp=before.regs .sp := by apply_lambda_simp
  have sp2 : (applyLambda2 before).regs .sp=before.regs .sp := by apply_lambda_simp
  have sp3 : (applyLambda3 before).regs .sp=before.regs .sp-2 := by apply_lambda_simp
  have layout : StackWordLayout (applyLambda2 before) ((applyLambda2 before).regs .sp-2) :=
    stack_decrement_layout (st := applyLambda2 before) cs ss 2
      (by rw [sp2]; omega) (by rw [sp2]; exact upper)
  have code3 : RuntimeCodeLoaded (applyLambda3 before) :=
    push_runtime_loaded code2 layout (.reg .di) 1
  have ip1 : (applyLambda1 before).ip=339 := by apply_lambda_simp; rw [entry]; rfl
  have ip2 : (applyLambda2 before).ip=341 := by apply_lambda_simp; rw [entry]; rfl
  have ip3 : (applyLambda3 before).ip=342 := by apply_lambda_simp; rw [entry]; rfl
  have s0 : FullCore.step before=some (applyLambda1 before) :=
    apply_lambda_site_step code .function entry
  have s1 : FullCore.step (applyLambda1 before)=some (applyLambda2 before) :=
    apply_lambda_site_step code1 .tail ip1
  have s2 : FullCore.step (applyLambda2 before)=some (applyLambda3 before) :=
    apply_lambda_site_step code2 .save ip2
  have s3 : FullCore.step (applyLambda3 before)=some (applyLambda4 before) :=
    apply_lambda_site_step code3 .parameters ip3
  have r0 : RuntimeCore.Step before (applyLambda1 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s0 false⟩
  have r1 : RuntimeCore.Step (applyLambda1 before) (applyLambda2 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s1 false⟩
  have r2 : RuntimeCore.Step (applyLambda2 before) (applyLambda3 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s2 false⟩
  have r3 : RuntimeCore.Step (applyLambda3 before) (applyLambda4 before) :=
    ⟨false,ArchitectureCore.full_step_all_choices s3 false⟩
  have outside0 : OutsideInterpreterWriteFrame before (applyLambda1 before) := by
    intro point outsidePoint
    rfl
  have outside1 : OutsideInterpreterWriteFrame (applyLambda1 before) (applyLambda2 before) := by
    intro point outsidePoint
    rfl
  have outside2 := FirmwareAdmittedAnonymousDispatchFrameDraft.anonymous_push341_intrinsic_outside ss lower upper
  have outside3 : OutsideInterpreterWriteFrame (applyLambda3 before) (applyLambda4 before) := by
    intro point outsidePoint
    rfl
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have active1 : ¬ceiling<((applyLambda1 before).regs .sp).toNat := by rw [sp1]; omega
  have active2 : ¬ceiling<((applyLambda2 before).regs .sp).toNat := by rw [sp2]; omega
  have active3 : ¬ceiling<((applyLambda3 before).regs .sp).toNat := by rw [sp3,decrement]; omega
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      4 before (applyLambda4 before) world world [] :=
    .cpu (by omega) r0 outside0 (.cpu active1 r1 outside1
      (.cpu active2 r2 outside2 (.cpu active3 r3 outside3 (.zero _ _))))
  exact ⟨actualPrefix,full,.succ r0 (.succ r1 (.succ r2 (.succ r3 (.zero _)))),
    finalHeap,finalCode,finalIp,(apply_lambda_frame before).1⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousLambdaPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousLambdaPrefixDraft.admitted_anonymous_lambda_four_prefix


namespace SectorLisp.X86.FirmwareAdmittedAnonymousBodyEntryStageDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Earlier genuine finite Pairlis
produces the local posts and compatibility consumed here. The original
anonymous goal acquires no successful endpoint or frame premise. -/
theorem admitted_anonymous_actual_body_entry_stage
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before start middle : State}
    {limit bodyReserve address : Nat}
    {functionTail parameters arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} {world : BiosWorld}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (source : ApplyAnonymousPost input.eval before start functionTail parameters (runtimeNames input) input.finish)
    (bindingPost : PairlisRunPost input.eval start middle data extended)
    (currentSpare : RuntimeSpareRep (runtimePairlis input data) middle limit)
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (initial : Compatible middle world) :
    AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      3 middle (evCadr3 middle) world world [] ∧
    FullCore.Steps 3 middle (evCadr3 middle) ∧ RuntimeCore.Steps 3 middle (evCadr3 middle) ∧
    ApplyBodyEntryPost input.eval before (evCadr3 middle) data functionTail parameters extended bodyTail body
      (runtimeNames input) input.finish ∧
    RuntimeSpareRep (runtimePairlis input data) (evCadr3 middle) limit ∧
    RuntimeEvalEntry (runtimePairlis input data) (evCadr3 middle) limit bodyReserve body extended ∧
    RuntimeRecursiveInvariant (runtimePairlis input data) ∧ Compatible (evCadr3 middle) world ∧
    (evCadr3 middle).regs .sp=before.regs .sp := by
  obtain ⟨setup,spare,entry,invariantOut,stack⟩ :=
    FirmwareAdmittedAnonymousBodyResourceDraft.runtime_anonymous_actual_body_entry_resources
      parent invariant source bindingPost currentSpare bindings currentTail currentBody
  have minimum : 16≤max 16 bodyReserve := Nat.le_max_left _ _
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) (by omega)
  have middleNat : (middle.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [bindingPost.stack,source.stack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  obtain ⟨actualPrefix,full,runtime,code,ip,restored,memory⟩ :=
    FirmwareAdmittedAnonymousBodyReadPrefixDraft.admitted_anonymous_body_three_prefix
      (Protected := Protected) (ceiling := (before.regs .sp).toNat)
      bindingPost.code bindingPost.continuation
      (by rw [middleNat]; have upper := parent.room.upper; omega)
      (by rw [middleNat]; have lower := floor.1; omega) world
  exact ⟨actualPrefix,full,runtime,setup,spare,entry,invariantOut,
    AdmittedBiosPrefix.compatible transport actualPrefix initial,stack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousBodyEntryStageDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousBodyEntryStageDraft.admitted_anonymous_actual_body_entry_stage


namespace SectorLisp.X86.FirmwareAdmittedPairlisBodyDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Exact actual11 + actual9 + Runtime3.
Host supplies the current small first/second/tail components and PairlisBody.
The original full body post is retained; no successful trace premise is added. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_body_twenty_three {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      23 st (pairlisBody st) world world [] ∧ RuntimeCore.Steps 23 st (pairlisBody st) ∧
    PairlisBodyPost semantic st (pairlisBody st) p q ps qs environment := by
  obtain ⟨firstPrefix,firstRuntime,firstFull,firstPost⟩ :=
    FirmwareAdmittedPairlisFirstElevenDraft.admitted_pairlis_first_eleven
      (rounds:=0) world rep loaded entry (by simpa using room) parameterCell argumentCell
      parameterWord argumentWord forward bx cs ss lower upper bounded atomicBelow
  have firstStack : ((pairlisFirst st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [firstPost.stack,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have bindingBound : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next (.cell semantic.data.next) := by
    change semantic.data.next < semantic.data.next+1
    omega
  have environmentBound' : PtrInHeap (AssemblyLisp.alloc semantic p q).data.next environment :=
    ptrInHeap_mono (by change semantic.data.next ≤ semantic.data.next+1; omega) environmentBound
  have firstRoom : (AssemblyLisp.alloc semantic p q).data.next+1 < 8192 := by
    change semantic.data.next+1+1 < 8192
    omega
  have firstLower : 514 ≤ ((pairlisFirst st).regs .sp).toNat := by rw [firstStack]; omega
  have firstUpper : ((pairlisFirst st).regs .sp).toNat+1 < 32768 := by rw [firstStack]; omega
  have firstAtomic : ∀ symbol car cdr,
      (AssemblyLisp.alloc semantic p q).atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisFirst st).regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have below := atomicBelow symbol car cdr defined
    rw [firstStack]
    omega
  have firstBound : ((pairlisFirst st).regs .sp).toNat≤ceiling := by rw [firstStack]; omega
  obtain ⟨secondPrefix,secondRuntime,secondPost⟩ := FirmwareAdmittedPairlisSecondNineDraft.admitted_pairlis_second_nine world
    firstPost.representation firstPost.binding (firstPost.environment.trans environmentWord)
    bindingBound environmentBound' firstPost.code firstPost.returned firstRoom
    (firstPost.bx.trans bx) ((congrFun firstPost.segments .cs).trans cs)
    ((congrFun firstPost.segments .ss).trans ss) firstLower firstUpper firstAtomic firstBound
  have secondStack : ((pairlisSecond (pairlisFirst st)).regs .sp).toNat=(st.regs .sp).toNat-2 := by
    rw [secondPost.stack]
    exact firstStack
  have tailUpper : ((pairlisSecond (pairlisFirst st)).regs .sp).toNat+3<32768 := by
    rw [secondStack]
    omega
  have tailBound : ((pairlisSecond (pairlisFirst st)).regs .sp).toNat+2≤ceiling := by
    rw [secondStack]
    omega
  obtain ⟨tailPrefix,tailRuntime,tailCode,tailIp,tailSp⟩ := FirmwareAdmittedPairlisTailDraft.admitted_pairlis_tail_three world secondPost.code
    secondPost.returned (by omega) tailBound
  have combined : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      23 st (pairlisBody st) world world [] := by
    simpa only [List.nil_append,pairlisBody] using (firstPrefix.append_prefix secondPrefix).append_prefix tailPrefix
  have runtime : RuntimeCore.Steps 23 st (pairlisBody st) :=
    runtime_append (runtime_append firstRuntime secondRuntime) tailRuntime
  have post := (pairlis_body_execution rep parameterCell argumentCell parameterWord argumentWord
    environmentWord environmentBound forward loaded entry room bx cs ss lower upper atomicBelow).2.1
  exact ⟨combined,runtime,post⟩

end SectorLisp.X86.FirmwareAdmittedPairlisBodyDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisBodyDraft.admitted_pairlis_body_twenty_three


namespace SectorLisp.X86.FirmwareAdmittedAnonymousBodyObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedFixedRuntimeCurrentDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Current genuine body3 resources
construct the exact same fixed FullCore3 CPU states before consuming SAME tail.
Original full body-entry post, whole spare, invariant and Compatible remain. -/
theorem admitted_anonymous_actual_body_entry_observed_suffix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before start middle : State}
    {limit bodyReserve address : Nat}
    {functionTail parameters arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} {world after : BiosWorld} {count : Nat} {actual : State} {events : List BiosEvent}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (source : ApplyAnonymousPost input.eval before start functionTail parameters (runtimeNames input) input.finish)
    (bindingPost : PairlisRunPost input.eval start middle data extended)
    (currentSpare : RuntimeSpareRep (runtimePairlis input data) middle limit)
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (initial : Compatible middle world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count middle actual world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        3 middle (evCadr3 middle) world world [] ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (evCadr3 middle) actual world after events ∧
      ApplyBodyEntryPost input.eval before (evCadr3 middle) data functionTail parameters extended bodyTail body
        (runtimeNames input) input.finish ∧
      RuntimeSpareRep (runtimePairlis input data) (evCadr3 middle) limit ∧
      RuntimeEvalEntry (runtimePairlis input data) (evCadr3 middle) limit bodyReserve body extended ∧
      RuntimeRecursiveInvariant (runtimePairlis input data) ∧ Compatible (evCadr3 middle) world ∧
      (evCadr3 middle).regs .sp=before.regs .sp ∧ (evCadr3 middle).ip=409 := by
  obtain ⟨actualPrefix,full,runtime,post,spare,entry,invariantOut,compatible,stack⟩ :=
    FirmwareAdmittedAnonymousBodyEntryStageDraft.admitted_anonymous_actual_body_entry_stage
      transport parent invariant source bindingPost currentSpare bindings currentTail currentBody initial
  obtain ⟨remaining,cost,tail⟩ := admitted_fixed_runtime_prefix_suffix
    (FixedRuntimeSteps.of_full_core full) actualPrefix observed
  exact ⟨remaining,cost,actualPrefix,tail,post,spare,entry,invariantOut,compatible,stack,entry.entry⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousBodyObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousBodyObservedCurrentDraft.admitted_anonymous_actual_body_entry_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedAnonymousSixPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Current dispatcher2, lambda4 and
pure original resource47 construct the exact six-step Pairlis entry.
No finite Pairlis or successful body execution is an input to this stage. -/
theorem admitted_runtime_anonymous_six_prefix
    {Protected : Address → Prop} {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit reserve address : Nat} {tag functionTail parameters savedBodyTail arguments environment : Ptr}
    (auxiliary : Bool)
    (parent : RuntimeApplyEntry semantic before limit reserve (.cell address) arguments environment)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (covered : 6≤reserve) :
    AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      6 before (applyAnonymousPrefix auxiliary before) semantic.eval.world semantic.eval.world [] ∧
    ApplyAnonymousPost semantic.eval before (applyAnonymousPrefix auxiliary before)
      functionTail parameters (runtimeNames semantic) semantic.finish ∧
    RuntimeSpareRep semantic (applyAnonymousPrefix auxiliary before) limit ∧
    RuntimeCallPre semantic (applyAnonymousPrefix auxiliary before) limit 4 environment ∧
    ArchitectureCore.Steps 6 before (applyAnonymousPrefix auxiliary before) ∧
    (applyAnonymousPrefix auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 := by
  obtain ⟨post,spare,common,architecture,stack⟩ :=
    FirmwareAdmittedAnonymousPrepResourceDraft.runtime_anonymous_actual_pairlis_entry_resources
      auxiliary parent functionCell tailCell covered
  obtain ⟨dispatchPrefix,dispatchRuntime,dispatchCode,dispatchFrame,dispatchTarget⟩ :=
    FirmwareAdmittedAnonymousDispatchFrameDraft.admitted_apply_dispatch_two_prefix
      (Protected := Protected) auxiliary parent.code parent.entry (Nat.le_refl _) semantic.eval.world
  have sourceRep := pairlis_control_eval_memory parent.representation.runtime.evaluation dispatchFrame
  have entry := apply_cell_dispatch parent.representation.runtime.evaluation.heap functionCell
    parent.functionWord parent.entry auxiliary
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have sourceStack := congrFun dispatchFrame.registers .sp
  obtain ⟨lambdaPrefix,full,runtime,heap,code,ip,lambdaStack⟩ :=
    FirmwareAdmittedAnonymousLambdaPrefixDraft.admitted_anonymous_lambda_four_prefix
      sourceRep.heap dispatchCode entry
      ((congrFun dispatchFrame.segments .cs).trans parent.cs)
      ((congrFun dispatchFrame.segments .ss).trans parent.ss)
      (by rw [sourceStack]; exact floor.1) (by rw [sourceStack]; exact parent.room.upper)
      (by rw [sourceStack]; exact Nat.le_refl _) semantic.eval.world
  have whole : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      6 before (applyAnonymousPrefix auxiliary before) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append,applyAnonymousPrefix] using dispatchPrefix.append_prefix lambdaPrefix
  exact ⟨whole,post,spare,common,architecture,stack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousSixPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousSixPrefixDraft.admitted_runtime_anonymous_six_prefix


namespace SectorLisp.X86.FirmwareAdmittedPairlisBodyObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedFixedRuntimeCurrentDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Genuinely construct actual body23
and its all-choice Runtime certificate, then consume the SAME observation.
No TEST is inside body23; the Runtime-only JMP365 retains its real certificate. -/
theorem admitted_pairlis_body_twenty_three_observed_suffix {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {count : Nat} {actual : State} {after : BiosWorld} {events : List BiosEvent} {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (bounded : (st.regs .sp).toNat≤ceiling)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count st actual world after events) :
    ∃ remaining,
      count=23+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        23 st (pairlisBody st) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (pairlisBody st) actual world after events ∧
      RuntimeCore.Steps 23 st (pairlisBody st) ∧
      PairlisBodyPost semantic st (pairlisBody st) p q ps qs environment := by
  obtain ⟨actualPrefix,runtime,post⟩ :=
    FirmwareAdmittedPairlisBodyDraft.admitted_pairlis_body_twenty_three world rep parameterCell
      argumentCell parameterWord argumentWord environmentWord environmentBound forward loaded
      entry room bx cs ss lower upper atomicBelow bounded
  have fixed := FirmwareAdmittedPairlisBodyFixedDraft.pairlis_body_twenty_three_fixed_runtime
    rep parameterCell argumentCell parameterWord argumentWord environmentWord environmentBound
    forward loaded entry room bx cs ss lower upper atomicBelow
  obtain ⟨remaining,cost,tail⟩ := admitted_fixed_runtime_prefix_suffix fixed actualPrefix observed
  exact ⟨remaining,cost,actualPrefix,tail,runtime,post⟩

end SectorLisp.X86.FirmwareAdmittedPairlisBodyObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisBodyObservedDraft.admitted_pairlis_body_twenty_three_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedPairlisIterationDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Actual TEST2 + body23 forms one
nonempty round. Public semantic source-cell fetch derives the nonzero branch;
undefined TEST auxiliary is an explicit choice, not a fixed observed choice. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_iteration_twenty_five {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (auxiliary : Bool) (bounded : (st.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      25 st (pairlisIteration auxiliary st) world world [] ∧
    RuntimeCore.Steps 25 st (pairlisIteration auxiliary st) ∧
    PairlisIterationPost semantic st (pairlisIteration auxiliary st) p q ps qs environment := by
  have nonzero := pairlis_parameter_word_nonzero rep.heap parameterCell parameterWord
  have frame := pairlis_dispatch_frame auxiliary st
  have prefixRep := pairlis_control_eval_memory rep frame
  have prefixCode : RuntimeCodeLoaded (pairlisDispatch auxiliary st) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using loaded index inside
  have prefixEntry := pairlis_nonempty_dispatch_ip entry nonzero auxiliary
  have prefixLower : 516 ≤ ((pairlisDispatch auxiliary st).regs .sp).toNat := by
    rw [frame.registers]
    exact lower
  have prefixUpper : ((pairlisDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [frame.registers]
    exact upper
  have prefixAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisDispatch auxiliary st).regs .sp).toNat-4 := by
    rw [frame.registers]
    exact atomicBelow
  obtain ⟨bodyPrefix,bodyRuntime,bodyPost⟩ := FirmwareAdmittedPairlisBodyDraft.admitted_pairlis_body_twenty_three world prefixRep parameterCell argumentCell
    ((congrFun frame.registers .di).trans parameterWord)
    ((congrFun frame.registers .si).trans argumentWord)
    ((congrFun frame.registers .dx).trans environmentWord) environmentBound
    (frame.direction.trans forward) prefixCode prefixEntry room
    ((congrFun frame.registers .bx).trans bx)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    prefixLower prefixUpper prefixAtomic (by rw [frame.registers]; exact bounded)
  obtain ⟨dispatchPrefix,dispatchRuntime⟩ := FirmwareAdmittedPairlisDispatchDraft.admitted_pairlis_dispatch_two world loaded entry bounded auxiliary
  have combined : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      25 st (pairlisIteration auxiliary st) world world [] := by
    simpa only [List.nil_append,pairlisIteration] using dispatchPrefix.append_prefix bodyPrefix
  have runtime : RuntimeCore.Steps 25 st (pairlisIteration auxiliary st) := runtime_append dispatchRuntime bodyRuntime
  exact ⟨combined,runtime,pairlis_body_post_transport frame bodyPost⟩

end SectorLisp.X86.FirmwareAdmittedPairlisIterationDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisIterationDraft.admitted_pairlis_iteration_twenty_five


namespace SectorLisp.X86.FirmwareAdmittedAnonymousSixObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedFixedRuntimeCurrentDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Actual TEST334 auxiliary is extracted
from SAME observation, JNS336 then consumes the SAME tail. Actual Full4 lambda
CPU certificates and genuine Prefix4 consume to344; original resources use
that SAME auxiliary. No false-choice or raw-to-admitted inversion is used. -/
theorem admitted_runtime_anonymous_six_observed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit reserve address count : Nat} {after : BiosWorld} {events : List BiosEvent}
    {tag functionTail parameters savedBodyTail arguments environment : Ptr}
    (parent : RuntimeApplyEntry input before limit reserve (.cell address) arguments environment)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (covered : 6≤reserve) (initial : Compatible before input.eval.world)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after events) :
    ∃ auxiliary remaining,
      count=6+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        6 before (applyAnonymousPrefix auxiliary before) input.eval.world input.eval.world [] ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining (applyAnonymousPrefix auxiliary before) actual input.eval.world after events ∧
      ApplyAnonymousPost input.eval before (applyAnonymousPrefix auxiliary before)
        functionTail parameters (runtimeNames input) input.finish ∧
      RuntimeSpareRep input (applyAnonymousPrefix auxiliary before) limit ∧
      RuntimeCallPre input (applyAnonymousPrefix auxiliary before) limit 4 environment ∧
      ArchitectureCore.Steps 6 before (applyAnonymousPrefix auxiliary before) ∧
      Compatible (applyAnonymousPrefix auxiliary before) input.eval.world ∧
      (applyAnonymousPrefix auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 := by
  have testEntry : before.ip=BitVec.ofNat 16 (applyDispatchSiteOffset .test) := parent.entry.trans (by decide)
  obtain ⟨auxiliary,testRemaining,testCount,testFrame,testTail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
      (fun auxiliary => apply_dispatch_site_step parent.code .test testEntry auxiliary)
      (Nat.not_lt_of_ge (Nat.le_refl _)) observed
  have testCode : RuntimeCodeLoaded (applyTest auxiliary before) := parent.code
  have testActive : ¬(before.regs .sp).toNat<((applyTest auxiliary before).regs .sp).toNat :=
    Nat.not_lt_of_ge (Nat.le_refl _)
  have branchInstruction : ∀ choice, RuntimeCore.stepWithAuxiliary choice (applyTest auxiliary before)=
      some (applyDispatch auxiliary before) := by
    intro choice
    exact apply_dispatch_site_step testCode .branch (apply_test_ip auxiliary parent.entry) choice
  obtain ⟨branchAuxiliary,branchRemaining,branchCount,branchFrame,branchTail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head branchInstruction testActive testTail
  obtain ⟨dispatchPrefix,dispatchRuntime,dispatchCode,dispatchFrame,dispatchIp⟩ :=
    FirmwareAdmittedAnonymousDispatchFrameDraft.admitted_apply_dispatch_two_prefix (Protected:=Protected) auxiliary
      parent.code parent.entry (Nat.le_refl _) input.eval.world
  have target := apply_cell_dispatch parent.representation.runtime.evaluation.heap functionCell
    parent.functionWord parent.entry auxiliary
  have sourceRep := pairlis_control_eval_memory parent.representation.runtime.evaluation dispatchFrame
  have sourceStack := congrFun dispatchFrame.registers .sp
  have floor := runtime_stack_room_prefix_floor parent.room (used:=6) covered
  obtain ⟨lambdaPrefix,lambdaFull,lambdaRuntime,lambdaHeap,lambdaCode,lambdaIp,lambdaStack⟩ :=
    FirmwareAdmittedAnonymousLambdaPrefixDraft.admitted_anonymous_lambda_four_prefix
      (ceiling:=(before.regs .sp).toNat) sourceRep.heap dispatchCode target
      ((congrFun dispatchFrame.segments .cs).trans parent.cs)
      ((congrFun dispatchFrame.segments .ss).trans parent.ss)
      (by rw [sourceStack]; exact floor.1) (by rw [sourceStack]; exact parent.room.upper)
      (by rw [sourceStack]; exact Nat.le_refl _) input.eval.world
  obtain ⟨remaining,lambdaCost,last⟩ := admitted_fixed_runtime_prefix_suffix
    (FixedRuntimeSteps.of_full_core lambdaFull) lambdaPrefix branchTail
  obtain ⟨wholePrefix,post,spare,common,architecture,stack⟩ :=
    FirmwareAdmittedAnonymousSixPrefixDraft.admitted_runtime_anonymous_six_prefix
      (Protected:=Protected) auxiliary parent functionCell tailCell covered
  exact ⟨auxiliary,remaining,by omega,wholePrefix,last,post,spare,common,architecture,
    wholePrefix.compatible transport initial,stack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousSixObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousSixObservedCurrentDraft.admitted_runtime_anonymous_six_observed_entry


namespace SectorLisp.X86.FirmwareAdmittedPairlisFiniteDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host needs the current genuine round25
and dispatch2, PairlisRefinement and PrefixAppend. The ORIGINAL semantic
PairlisCount and ORIGINAL capacity provide every recursive source obligation.
The full PairlisRunPost ends at404 with the same SP; no Until is asserted. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_count_prefix {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyLisp.EvalState) (same : semantic.data = data) {machine : State}
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di = encodePtr parameters)
    (argumentWord : machine.regs .si = encodePtr arguments)
    (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction = false) (loaded : RuntimeCodeLoaded machine)
    (entry : machine.ip = 344) (space : data.next+2*rounds < 8192) (bx : machine.regs .bx = 2)
    (cs : machine.segments .cs = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 516 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (machine.regs .sp).toNat-4) (bounded : (machine.regs .sp).toNat≤ceiling) :
    ∃ out : State,
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount rounds) machine out world world [] ∧
      RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic machine out finalData result := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded
  induction run with
  | nil data arguments environment =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded
    have empty : machine.regs .di = 0 := by simpa [encodePtr] using parameterWord
    obtain ⟨actualPrefix,runtime⟩ := FirmwareAdmittedPairlisDispatchDraft.admitted_pairlis_dispatch_two world loaded entry bounded false
    have post := pairlis_nil_run_post same rep loaded entry empty environmentWord environmentBound false
    exact ⟨pairlisDispatch false machine,actualPrefix,runtime,post⟩
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded
    have inputParameters : Lisp.fetch semantic.data.heap parameters = some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.data.heap arguments = some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentRoom : semantic.data.next+2 < 8192 := by rw [same]; omega
    let nextSemantic := pairlisBindingState semantic p q environment
    have nextSame : nextSemantic.data =
        Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.data p q) (.cell semantic.data.next) environment = _
      rw [same]
    have nextBound : PtrInHeap nextSemantic.data.next (.cell (data.next+1)) := by
      rw [nextSame]
      change data.next+1 < data.next+2
      omega
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds < 8192 := by
      change data.next+2+2*rounds < 8192
      omega
    have continueRun : ∀ middle : State,
        PairlisIterationPost semantic machine middle p q ps qs environment →
        ∃ out : State,
          AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
            (AssemblyLisp.pairlisInstructionCount rounds) middle out world world [] ∧
          RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) middle out ∧
          PairlisRunPost nextSemantic middle out finalData result := by
      intro middle sourcePrefix
      have nextEnvironmentWord : middle.regs .dx = encodePtr (.cell (data.next+1)) := by
        simpa only [same] using sourcePrefix.newEnvironment
      have nextLower : 516 ≤ (middle.regs .sp).toNat := by rw [sourcePrefix.stack]; exact lower
      have nextUpper : (middle.regs .sp).toNat+1 < 32768 := by rw [sourcePrefix.stack]; exact upper
      have nextAtomic : ∀ symbol car cdr, nextSemantic.atomicFields symbol = some (car,cdr) →
          symbol+3 < (middle.regs .sp).toNat-4 := by
        intro symbol car cdr defined
        rw [sourcePrefix.stack]
        exact atomicBelow symbol car cdr defined
      exact ih (semantic := nextSemantic) (same := nextSame) (machine := middle) sourcePrefix.representation sourcePrefix.parameters sourcePrefix.arguments
        nextEnvironmentWord nextBound (sourcePrefix.direction.trans forward) sourcePrefix.code sourcePrefix.entry nextSpace
        (sourcePrefix.bx.trans bx) ((congrFun sourcePrefix.segments .cs).trans cs)
        ((congrFun sourcePrefix.segments .ss).trans ss) nextLower nextUpper nextAtomic (by rw [sourcePrefix.stack]; exact bounded)
    obtain ⟨iterationPrefix,iterationRuntime,iterationPost⟩ := FirmwareAdmittedPairlisIterationDraft.admitted_pairlis_iteration_twenty_five world rep inputParameters inputArguments parameterWord
      argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss lower upper atomicBelow false bounded
    obtain ⟨out,suffixPrefix,suffixRuntime,suffixPost⟩ := continueRun (pairlisIteration false machine) iterationPost
    have combined : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount (rounds+1)) machine out world world [] := by
      rw [AssemblyLisp.pairlis_instruction_count_succ]
      simpa only [List.nil_append] using iterationPrefix.append_prefix suffixPrefix
    have runtime : RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount (rounds+1)) machine out := by
      rw [AssemblyLisp.pairlis_instruction_count_succ]
      exact runtime_append iterationRuntime suffixRuntime
    exact ⟨out,combined,runtime,pairlis_run_post_transport iterationPost suffixPost⟩

/- The original spare interval is reconstructed from actual RuntimeSteps,
full PairlisRunPost and the public lower-frame theorem, not an endpoint oracle. -/
end SectorLisp.X86.FirmwareAdmittedPairlisFiniteDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisFiniteDraft.admitted_pairlis_count_prefix


namespace SectorLisp.X86.FirmwareAdmittedPairlisIterationObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Each actual TEST auxiliary is extracted
from SAME dispatch2, then its actual body23 fixed CPU actualPrefix consumes that tail.
Original source-cell semantics derive the nonempty branch, not a branch oracle. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_iteration_twenty_five_observed_suffix {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {count : Nat} {actual : State} {after : BiosWorld} {events : List BiosEvent} {semantic : AssemblyLisp.EvalState} {st : State}
    {parameters arguments p ps q qs environment : Ptr} (rep : EvalMemoryRep semantic st)
    (parameterCell : Lisp.fetch semantic.data.heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch semantic.data.heap arguments = some (q,qs))
    (parameterWord : st.regs .di = encodePtr parameters)
    (argumentWord : st.regs .si = encodePtr arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 344) (room : semantic.data.next+2 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) (bounded : (st.regs .sp).toNat≤ceiling)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count st actual world after events) :
    ∃ auxiliary remaining,
      count=25+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        25 st (pairlisIteration auxiliary st) world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining (pairlisIteration auxiliary st) actual world after events ∧
      RuntimeCore.Steps 25 st (pairlisIteration auxiliary st) ∧
      PairlisIterationPost semantic st (pairlisIteration auxiliary st) p q ps qs environment := by
  obtain ⟨auxiliary,dispatchRemaining,dispatchCost,dispatchPrefix,dispatchTail,dispatchRuntime,frame⟩ :=
    FirmwareAdmittedPairlisObservedDispatchDraft.admitted_pairlis_observed_dispatch_two loaded entry bounded observed
  have nonzero := pairlis_parameter_word_nonzero rep.heap parameterCell parameterWord
  have prefixRep := pairlis_control_eval_memory rep frame
  have prefixCode : RuntimeCodeLoaded (pairlisDispatch auxiliary st) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using loaded index inside
  have prefixEntry := pairlis_nonempty_dispatch_ip entry nonzero auxiliary
  have prefixLower : 516 ≤ ((pairlisDispatch auxiliary st).regs .sp).toNat := by
    rw [frame.registers]
    exact lower
  have prefixUpper : ((pairlisDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [frame.registers]
    exact upper
  have prefixAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((pairlisDispatch auxiliary st).regs .sp).toNat-4 := by
    rw [frame.registers]
    exact atomicBelow
  obtain ⟨remaining,bodyCost,bodyPrefix,bodyTail,bodyRuntime,bodyPost⟩ := FirmwareAdmittedPairlisBodyObservedDraft.admitted_pairlis_body_twenty_three_observed_suffix world prefixRep parameterCell argumentCell
    ((congrFun frame.registers .di).trans parameterWord)
    ((congrFun frame.registers .si).trans argumentWord)
    ((congrFun frame.registers .dx).trans environmentWord) environmentBound
    (frame.direction.trans forward) prefixCode prefixEntry room
    ((congrFun frame.registers .bx).trans bx)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    prefixLower prefixUpper prefixAtomic (by rw [frame.registers]; exact bounded) dispatchTail
  have combined : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      25 st (pairlisIteration auxiliary st) world world [] := by
    simpa only [List.nil_append,pairlisIteration] using dispatchPrefix.append_prefix bodyPrefix
  have runtime : RuntimeCore.Steps 25 st (pairlisIteration auxiliary st) :=
    runtime_append dispatchRuntime bodyRuntime
  exact ⟨auxiliary,remaining,by omega,combined,bodyTail,runtime,pairlis_body_post_transport frame bodyPost⟩

end SectorLisp.X86.FirmwareAdmittedPairlisIterationObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisIterationObservedDraft.admitted_pairlis_iteration_twenty_five_observed_suffix


namespace SectorLisp.X86.FirmwareAdmittedPairlisFiniteObservedDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. ORIGINAL finite PairlisCount induction
extracts its actual TEST auxiliary from SAME observation in every round.
Actual remaining count/world/events survive through404; full original run post
and same-SP nonstopping actualPrefix are retained, with no false-choice inversion. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      RuntimeCore.Steps.succ instruction (ih second)

theorem admitted_pairlis_count_observed_prefix {Protected : Address → Prop} {ceiling : Nat} (world : BiosWorld) {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds : Nat}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyLisp.EvalState) (same : semantic.data = data) {machine actual : State} {count : Nat} {after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic machine)
    (parameterWord : machine.regs .di = encodePtr parameters)
    (argumentWord : machine.regs .si = encodePtr arguments)
    (environmentWord : machine.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap semantic.data.next environment)
    (forward : machine.flags.direction = false) (loaded : RuntimeCodeLoaded machine)
    (entry : machine.ip = 344) (space : data.next+2*rounds < 8192) (bx : machine.regs .bx = 2)
    (cs : machine.segments .cs = 0x7c0) (ss : machine.segments .ss = 0x7c0)
    (lower : 516 ≤ (machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (machine.regs .sp).toNat-4) (bounded : (machine.regs .sp).toNat≤ceiling)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count machine actual world after events) :
    ∃ (out : State) (remaining : Nat), count=AssemblyLisp.pairlisInstructionCount rounds+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount rounds) machine out world world [] ∧
      RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic machine out finalData result ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining out actual world after events := by
  revert semantic same machine rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded count observed
  induction run with
  | nil data arguments environment =>
    intro semantic same machine count rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded observed
    have empty : machine.regs .di = 0 := by simpa [encodePtr] using parameterWord
    obtain ⟨auxiliary,remaining,cost,actualPrefix,suffix,runtime,dispatchFrame⟩ :=
      FirmwareAdmittedPairlisObservedDispatchDraft.admitted_pairlis_observed_dispatch_two loaded entry bounded observed
    have post := pairlis_nil_run_post same rep loaded entry empty environmentWord environmentBound auxiliary
    refine ⟨pairlisDispatch auxiliary machine,remaining,?_,actualPrefix,runtime,post,suffix⟩
    simpa only [AssemblyLisp.pairlisInstructionCount,Nat.mul_zero,Nat.zero_add] using cost
  | @binding data finalData parameters arguments environment p ps q qs result rounds parameterCell argumentCell tail ih =>
    intro semantic same machine count rep parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded observed
    have inputParameters : Lisp.fetch semantic.data.heap parameters = some (p,ps) := by
      rw [same]
      exact parameterCell
    have inputArguments : Lisp.fetch semantic.data.heap arguments = some (q,qs) := by
      rw [same]
      exact argumentCell
    have currentRoom : semantic.data.next+2 < 8192 := by rw [same]; omega
    let nextSemantic := pairlisBindingState semantic p q environment
    have nextSame : nextSemantic.data =
        Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment := by
      change Lisp.alloc (Lisp.alloc semantic.data p q) (.cell semantic.data.next) environment = _
      rw [same]
    have nextBound : PtrInHeap nextSemantic.data.next (.cell (data.next+1)) := by
      rw [nextSame]
      change data.next+1 < data.next+2
      omega
    have nextSpace : (Lisp.alloc (Lisp.alloc data p q) (.cell data.next) environment).next+2*rounds < 8192 := by
      change data.next+2+2*rounds < 8192
      omega
    have continueRun : ∀ (middle : State) (suffixCount : Nat),
        PairlisIterationPost semantic machine middle p q ps qs environment →
        AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
          suffixCount middle actual world after events →
        ∃ (out : State) (remaining : Nat), suffixCount=AssemblyLisp.pairlisInstructionCount rounds+remaining ∧
          AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
            (AssemblyLisp.pairlisInstructionCount rounds) middle out world world [] ∧
          RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) middle out ∧
          PairlisRunPost nextSemantic middle out finalData result ∧
          AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
            remaining out actual world after events := by
      intro middle suffixCount sourcePrefix sourceObserved
      have nextEnvironmentWord : middle.regs .dx = encodePtr (.cell (data.next+1)) := by
        simpa only [same] using sourcePrefix.newEnvironment
      have nextLower : 516 ≤ (middle.regs .sp).toNat := by rw [sourcePrefix.stack]; exact lower
      have nextUpper : (middle.regs .sp).toNat+1 < 32768 := by rw [sourcePrefix.stack]; exact upper
      have nextAtomic : ∀ symbol car cdr, nextSemantic.atomicFields symbol = some (car,cdr) →
          symbol+3 < (middle.regs .sp).toNat-4 := by
        intro symbol car cdr defined
        rw [sourcePrefix.stack]
        exact atomicBelow symbol car cdr defined
      exact ih (semantic := nextSemantic) (same := nextSame) (machine := middle) (count := suffixCount) sourcePrefix.representation sourcePrefix.parameters sourcePrefix.arguments
        nextEnvironmentWord nextBound (sourcePrefix.direction.trans forward) sourcePrefix.code sourcePrefix.entry nextSpace
        (sourcePrefix.bx.trans bx) ((congrFun sourcePrefix.segments .cs).trans cs)
        ((congrFun sourcePrefix.segments .ss).trans ss) nextLower nextUpper nextAtomic (by rw [sourcePrefix.stack]; exact bounded)
        sourceObserved
    obtain ⟨auxiliary,suffixCount,iterationCost,iterationPrefix,iterationTail,iterationRuntime,iterationPost⟩ :=
      FirmwareAdmittedPairlisIterationObservedDraft.admitted_pairlis_iteration_twenty_five_observed_suffix world rep inputParameters inputArguments parameterWord
        argumentWord environmentWord environmentBound forward loaded entry currentRoom bx cs ss lower upper
        atomicBelow bounded observed
    obtain ⟨out,remaining,suffixCost,suffixPrefix,suffixRuntime,suffixPost,suffix⟩ :=
      continueRun (pairlisIteration auxiliary machine) suffixCount iterationPost iterationTail
    have combined : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount (rounds+1)) machine out world world [] := by
      rw [AssemblyLisp.pairlis_instruction_count_succ]
      simpa only [List.nil_append] using iterationPrefix.append_prefix suffixPrefix
    have runtime : RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount (rounds+1)) machine out := by
      rw [AssemblyLisp.pairlis_instruction_count_succ]
      exact runtime_append iterationRuntime suffixRuntime
    refine ⟨out,remaining,?_,combined,runtime,pairlis_run_post_transport iterationPost suffixPost,suffix⟩
    rw [AssemblyLisp.pairlis_instruction_count_succ]
    omega

end SectorLisp.X86.FirmwareAdmittedPairlisFiniteObservedDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisFiniteObservedDraft.admitted_pairlis_count_observed_prefix


namespace SectorLisp.X86.FirmwareAdmittedPairlisFiniteSpareDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Host requires the genuine finite
count component plus PairlisCountLowerFrame and RuntimeSpare transport.
The only architecture observation below is erased from the constructed CPU
actualPrefix; its lower-frame theorem then preserves the ORIGINAL whole spare. -/
theorem admitted_pairlis_count_runtime_spare_prefix {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop} {ceiling : Nat} {data finalData : Lisp.State}
    {parameters arguments environment result : Ptr} {rounds limit : Nat}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyConcrete.RuntimeEvalState) (same : semantic.eval.data=data) {machine : State}
    (rep : RuntimeSpareRep semantic machine limit)
    (parameterWord : machine.regs .di=encodePtr parameters) (argumentWord : machine.regs .si=encodePtr arguments)
    (environmentWord : machine.regs .dx=encodePtr environment)
    (environmentBound : PtrInHeap semantic.eval.data.next environment)
    (forward : machine.flags.direction=false) (loaded : RuntimeCodeLoaded machine) (entry : machine.ip=344)
    (space : data.next+2*rounds<8192) (bx : machine.regs .bx=2)
    (cs : machine.segments .cs=0x7c0) (ss : machine.segments .ss=0x7c0)
    (lower : 516≤(machine.regs .sp).toNat) (upper : (machine.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(machine.regs .sp).toNat-4)
    (floor : limit<(machine.regs .sp).toNat-4) (bounded : (machine.regs .sp).toNat≤ceiling)
    (initial : Compatible machine semantic.eval.world) :
    ∃ out,
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount rounds) machine out semantic.eval.world semantic.eval.world [] ∧
      RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      BiosExecution (AssemblyLisp.pairlisInstructionCount rounds) machine out
        semantic.eval.world semantic.eval.world [] ∧
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic.eval machine out finalData result ∧
      RuntimeSpareRep (runtimePairlis semantic finalData) out limit ∧
      Compatible out semantic.eval.world := by
  obtain ⟨out,actualPrefix,runtime,post⟩ := FirmwareAdmittedPairlisFiniteDraft.admitted_pairlis_count_prefix semantic.eval.world run
    semantic.eval same rep.runtime.evaluation parameterWord argumentWord environmentWord
    environmentBound forward loaded entry space bx cs ss lower upper atomicBelow bounded
  have architecture := ArchitectureCore.base_steps_lift runtime
  have bios := bios_execution_base_steps runtime semantic.eval.world
  have frame := pairlis_count_lower_frame run semantic.eval same rep.runtime.evaluation
    parameterWord argumentWord environmentWord environmentBound forward loaded entry space bx cs ss
    lower upper atomicBelow rep.spare.bounded floor architecture
  have represented := runtime_lower_frame_rep (output := runtimePairlis semantic finalData)
    rep post.representation rfl rfl frame
  exact ⟨out,actualPrefix,runtime,bios,architecture,post,represented,actualPrefix.compatible transport initial⟩

/- Compatibility follows from the SAME constructed actualPrefix and visible transport.
It does not postulate an unrestricted firmware environment or a body evaluator. -/
end SectorLisp.X86.FirmwareAdmittedPairlisFiniteSpareDraft

#print axioms SectorLisp.X86.FirmwareAdmittedPairlisFiniteSpareDraft.admitted_pairlis_count_runtime_spare_prefix


namespace SectorLisp.X86.FirmwareAdmittedAnonymousPairlisObservedEntryCurrentDraft

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. The CURRENT actual-choice finite
primitive supplies the SAME actualPrefix/tail. Only forward CPU erasure calibrates
original lower-frame/wholeSpare; the typed current CallPre and Compat follow. -/
theorem admitted_runtime_pairlis_count_original_observed_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {data finalData : Lisp.State} {parameters arguments environment result : Ptr}
    {rounds limit reserve ceiling : Nat} {machine actual : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyConcrete.RuntimeEvalState) (same : semantic.eval.data=data)
    (parent : RuntimeCallPre semantic machine limit reserve environment) (entry : machine.ip=344)
    (covered : 4≤reserve) (parameterWord : machine.regs .di=encodePtr parameters)
    (argumentWord : machine.regs .si=encodePtr arguments)
    (space : data.next+2*rounds<8192) (bounded : (machine.regs .sp).toNat≤ceiling)
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (initial : Compatible machine world)
    (observed : AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
      count machine actual world after events) :
    ∃ (out : State) (remaining : Nat), count=AssemblyLisp.pairlisInstructionCount rounds+remaining ∧
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount rounds) machine out world world [] ∧
      AdmittedBiosUntil Protected (fun current => ceiling<(current.regs .sp).toNat)
        remaining out actual world after events ∧
      RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      BiosExecution (AssemblyLisp.pairlisInstructionCount rounds) machine out world world [] ∧
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic.eval machine out finalData result ∧
      RuntimeSpareRep (runtimePairlis semantic finalData) out limit ∧
      RuntimeCallPre (runtimePairlis semantic finalData) out limit reserve result ∧ Compatible out world := by
  obtain ⟨lower,floor,fields⟩ := runtime_stack_room_prefix_floor parent.room covered
  obtain ⟨out,remaining,cost,actualPrefix,runtime,post,suffix⟩ := FirmwareAdmittedPairlisFiniteObservedDraft.admitted_pairlis_count_observed_prefix world run
    semantic.eval same parent.representation.runtime.evaluation parameterWord argumentWord
    parent.environmentWord parent.environmentBound parent.direction parent.code entry space parent.bx
    parent.cs parent.ss lower parent.room.upper fields bounded observed
  have architecture := ArchitectureCore.base_steps_lift runtime
  have bios := bios_execution_base_steps runtime world
  have frame := pairlis_count_lower_frame run semantic.eval same parent.representation.runtime.evaluation
    parameterWord argumentWord parent.environmentWord parent.environmentBound parent.direction parent.code entry
    space parent.bx parent.cs parent.ss lower parent.room.upper fields parent.representation.spare.bounded floor architecture
  have represented := runtime_lower_frame_rep (output := runtimePairlis semantic finalData)
    parent.representation post.representation rfl rfl frame
  have zeroStack : out.regs .sp=machine.regs .sp-BitVec.ofNat 16 0 := by simpa using post.stack
  have room : RuntimeStackRoom (runtimePairlis semantic finalData) out limit reserve :=
    runtime_stack_room_child parent.room (offset := 0) (by simp) zeroStack rfl
  have common : RuntimeCallPre (runtimePairlis semantic finalData) out limit reserve result :=
    ⟨represented,post.code,(congrFun post.segments .cs).trans parent.cs,
      (congrFun post.segments .ss).trans parent.ss,(congrFun post.segments .es).trans parent.es,
      post.bx.trans parent.bx,post.direction.trans parent.direction,room,post.resultWord,post.resultBound⟩
  exact ⟨out,remaining,cost,actualPrefix,suffix,runtime,bios,architecture,post,represented,common,
    actualPrefix.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousPairlisObservedEntryCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousPairlisObservedEntryCurrentDraft.admitted_runtime_pairlis_count_original_observed_entry


namespace SectorLisp.X86.FirmwareAdmittedAnonymousPairlisEntryDraft

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Exact typed CallPre resources feed
CURRENT finite genuine actualPrefix plus whole spare. Only preserved SP at404 is
used to rebuild the original CallPre; no observed or successful run is supplied. -/
theorem admitted_runtime_pairlis_count_original_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {data finalData : Lisp.State} {parameters arguments environment result : Ptr}
    {rounds limit reserve ceiling : Nat} {machine : State}
    (run : AssemblyLisp.PairlisCount data parameters arguments environment finalData result rounds)
    (semantic : AssemblyConcrete.RuntimeEvalState) (same : semantic.eval.data=data)
    (parent : RuntimeCallPre semantic machine limit reserve environment) (entry : machine.ip=344)
    (covered : 4≤reserve) (parameterWord : machine.regs .di=encodePtr parameters)
    (argumentWord : machine.regs .si=encodePtr arguments)
    (space : data.next+2*rounds<8192) (bounded : (machine.regs .sp).toNat≤ceiling)
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (initial : Compatible machine semantic.eval.world) :
    ∃ out,
      AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
        (AssemblyLisp.pairlisInstructionCount rounds) machine out semantic.eval.world semantic.eval.world [] ∧
      RuntimeCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      BiosExecution (AssemblyLisp.pairlisInstructionCount rounds) machine out
        semantic.eval.world semantic.eval.world [] ∧
      ArchitectureCore.Steps (AssemblyLisp.pairlisInstructionCount rounds) machine out ∧
      PairlisRunPost semantic.eval machine out finalData result ∧
      RuntimeSpareRep (runtimePairlis semantic finalData) out limit ∧
      RuntimeCallPre (runtimePairlis semantic finalData) out limit reserve result ∧
      Compatible out semantic.eval.world := by
  obtain ⟨lower,floor,fields⟩ := runtime_stack_room_prefix_floor parent.room covered
  obtain ⟨out,actualPrefix,runtime,bios,architecture,post,represented,compatible⟩ :=
    FirmwareAdmittedPairlisFiniteSpareDraft.admitted_pairlis_count_runtime_spare_prefix
      transport run semantic same parent.representation parameterWord argumentWord
      parent.environmentWord parent.environmentBound parent.direction parent.code entry space
      parent.bx parent.cs parent.ss lower parent.room.upper fields floor bounded initial
  have zeroStack : out.regs .sp=machine.regs .sp-BitVec.ofNat 16 0 := by
    simpa using post.stack
  have room : RuntimeStackRoom (runtimePairlis semantic finalData) out limit reserve :=
    runtime_stack_room_child parent.room (offset := 0) (by simp) zeroStack rfl
  have common : RuntimeCallPre (runtimePairlis semantic finalData) out limit reserve result :=
    ⟨represented,post.code,(congrFun post.segments .cs).trans parent.cs,
      (congrFun post.segments .ss).trans parent.ss,(congrFun post.segments .es).trans parent.es,
      post.bx.trans parent.bx,post.direction.trans parent.direction,room,post.resultWord,post.resultBound⟩
  exact ⟨out,actualPrefix,runtime,bios,architecture,post,represented,common,compatible⟩

open FirmwareAdmittedCpuChoicesHeadDraft

/- A local certificate for genuinely auxiliary-independent CPU actions.
It is constructed from actual public finite instruction proofs; no final
Pairlis theorem accepts this certificate as a new caller assumption. -/
inductive FixedCpuSteps : Nat → State → State → Prop where
  | zero (st : State) : FixedCpuSteps 0 st st
  | succ {n : Nat} {st middle out : State}
      (instruction : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st=some middle)
      (tail : FixedCpuSteps n middle out) : FixedCpuSteps (n+1) st out

private theorem fixed_of_full {n : Nat} {before out : State}
    (actual : FullCore.Steps n before out) : FixedCpuSteps n before out := by
  induction actual with
  | zero st => exact .zero st
  | succ instruction tail ih => exact .succ (ArchitectureCore.full_step_all_choices instruction) ih

private theorem fixed_append {n m : Nat} {before middle out : State}
    (first : FixedCpuSteps n before middle) (second : FixedCpuSteps m middle out) :
    FixedCpuSteps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FixedCpuSteps.succ instruction (ih second)

private theorem full_append {n m : Nat} {before middle out : State}
    (first : FullCore.Steps n before middle) (second : FullCore.Steps m middle out) :
    FullCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FullCore.Steps.succ instruction (ih second)

end SectorLisp.X86.FirmwareAdmittedAnonymousPairlisEntryDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousPairlisEntryDraft.admitted_runtime_pairlis_count_original_entry


namespace SectorLisp.X86.FirmwareAdmittedAnonymousBodyFirstPrefixDraft

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Original four semantic fetches,
finite Pairlis and final capacity construct actual6 + finite25r+2 + actual3.
Body409 entry, invariant, whole spare and compatibility are derived outputs. -/
theorem admitted_runtime_apply_anonymous_body_entry_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {limit bodyReserve address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (initial : Compatible before input.eval.world)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192) :
    ∃ rounds child,
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (6+AssemblyLisp.pairlisInstructionCount rounds+3) before child input.eval.world input.eval.world [] ∧
      ApplyBodyEntryPost input.eval before child data functionTail parameters extended bodyTail body
        (runtimeNames input) input.finish ∧
      RuntimeSpareRep (runtimePairlis input data) child limit ∧
      RuntimeEvalEntry (runtimePairlis input data) child limit bodyReserve body extended ∧
      RuntimeRecursiveInvariant (runtimePairlis input data) ∧ Compatible child input.eval.world ∧
      child.regs .sp=before.regs .sp := by
  have minimum : 16≤max 16 bodyReserve := Nat.le_max_left _ _
  have covered : 6≤max 16 bodyReserve := by omega
  obtain ⟨setupPrefix,source,setupSpare,pairlisParent,setupArchitecture,setupStack⟩ :=
    FirmwareAdmittedAnonymousSixPrefixDraft.admitted_runtime_anonymous_six_prefix
      (Protected:=Protected) false parent functionCell tailCell covered
  have setupCompatible := setupPrefix.compatible transport initial
  have parameterWord := source.parameters
  have argumentWord := source.arguments.trans parent.argumentsWord
  have setupIp := source.entry
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have space : input.eval.data.next+2*rounds<8192 := by
    rw [←AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have startNat : ((applyAnonymousPrefix false before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [source.stack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have startBounded : ((applyAnonymousPrefix false before).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [startNat]
    omega
  obtain ⟨middle,pairlisPrefix,pairlisRuntime,pairlisBios,pairlisArchitecture,bindingPost,
      currentSpare,currentParent,middleCompatible⟩  :=
    FirmwareAdmittedAnonymousPairlisEntryDraft.admitted_runtime_pairlis_count_original_entry counted input rfl pairlisParent setupIp (by decide)
      parameterWord argumentWord space startBounded transport setupCompatible
  obtain ⟨bodyPrefix,bodyFull,bodyRuntime,bodyPost,bodySpare,bodyEntry,middleInvariant,bodyCompatible,bodyStack⟩ :=
    FirmwareAdmittedAnonymousBodyEntryStageDraft.admitted_anonymous_actual_body_entry_stage
      transport parent invariant source bindingPost currentSpare bindings currentTail currentBody middleCompatible
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (6+AssemblyLisp.pairlisInstructionCount rounds+3) before (evCadr3 middle)
      input.eval.world input.eval.world [] := by
    simpa only [List.nil_append] using (setupPrefix.append_prefix pairlisPrefix).append_prefix bodyPrefix
  exact ⟨rounds,evCadr3 middle,wholePrefix,bodyPost,bodySpare,bodyEntry,middleInvariant,bodyCompatible,bodyStack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousBodyFirstPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousBodyFirstPrefixDraft.admitted_runtime_apply_anonymous_body_entry_prefix


namespace SectorLisp.X86.FirmwareAdmittedAnonymousObservedBodyCurrentDraft

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Current actual-choice setup6,
finite25r+2 and body3 consume SAME observed tail into the original typed body
entry. All original resources, current-heap reads, worlds/events and guards stay. -/
theorem admitted_runtime_apply_anonymous_observed_body_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit bodyReserve address count : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest : Ptr}
    {data : Lisp.State} {after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry input before limit (max 16 bodyReserve) (.cell address) arguments environment)
    (invariant : RuntimeRecursiveInvariant input) (initial : Compatible before input.eval.world)
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (observed : AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after events) :
    ∃ rounds remaining child,
      count=(6+AssemblyLisp.pairlisInstructionCount rounds+3)+remaining ∧
      AdmittedBiosPrefix Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        (6+AssemblyLisp.pairlisInstructionCount rounds+3) before child input.eval.world input.eval.world [] ∧
      AdmittedBiosUntil Protected (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining child actual input.eval.world after events ∧
      ApplyBodyEntryPost input.eval before child data functionTail parameters extended bodyTail body
        (runtimeNames input) input.finish ∧
      RuntimeSpareRep (runtimePairlis input data) child limit ∧
      RuntimeEvalEntry (runtimePairlis input data) child limit bodyReserve body extended ∧
      RuntimeRecursiveInvariant (runtimePairlis input data) ∧ Compatible child input.eval.world ∧
      child.regs .sp=before.regs .sp := by
  have minimum : 16≤max 16 bodyReserve := Nat.le_max_left _ _
  have covered : 6≤max 16 bodyReserve := by omega
  have excluded : ∀ machine : State, (machine.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(machine.regs .sp).toNat := by
    intro machine bounded stopped
    omega
  obtain ⟨auxiliary,setupCount,setupCost,setupPrefix,setupSuffix,source,setupSpare,pairlisParent,
      setupArchitecture,setupCompatible,setupStack⟩ :=
    FirmwareAdmittedAnonymousSixObservedCurrentDraft.admitted_runtime_anonymous_six_observed_entry
      transport parent functionCell tailCell covered initial observed
  have setupIp := source.entry
  have parameterWord := source.parameters
  have argumentWord := source.arguments.trans parent.argumentsWord
  obtain ⟨rounds,counted⟩ := AssemblyLisp.pairlis_count_of_semantics bindings
  have space : input.eval.data.next+2*rounds<8192 := by
    rw [←AssemblyLisp.pairlis_count_frontier counted]
    exact capacity
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  have startNat : ((applyAnonymousPrefix auxiliary before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [source.stack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have startBounded : ((applyAnonymousPrefix auxiliary before).regs .sp).toNat≤(before.regs .sp).toNat := by
    rw [startNat]
    omega
  obtain ⟨middle,bodyCount,pairlisCost,pairlisPrefix,pairlisSuffix,pairlisRuntime,pairlisBios,
      pairlisArchitecture,bindingPost,currentSpare,currentParent,middleCompatible⟩ :=
    FirmwareAdmittedAnonymousPairlisObservedEntryCurrentDraft.admitted_runtime_pairlis_count_original_observed_entry counted input rfl pairlisParent setupIp (by decide)
      parameterWord argumentWord space startBounded transport setupCompatible setupSuffix
  obtain ⟨remaining,bodyCost,bodyPrefix,bodySuffix,bodyPost,bodySpare,bodyEntry,middleInvariant,
      bodyCompatible,bodyStack,bodyIp⟩ :=
    FirmwareAdmittedAnonymousBodyObservedCurrentDraft.admitted_anonymous_actual_body_entry_observed_suffix transport parent invariant source bindingPost
      currentSpare bindings currentTail currentBody middleCompatible pairlisSuffix
  have wholePrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (6+AssemblyLisp.pairlisInstructionCount rounds+3) before (evCadr3 middle)
      input.eval.world input.eval.world [] := by
    simpa only [List.nil_append] using (setupPrefix.append_prefix pairlisPrefix).append_prefix bodyPrefix
  exact ⟨rounds,remaining,evCadr3 middle,by omega,wholePrefix,bodySuffix,bodyPost,bodySpare,bodyEntry,
    middleInvariant,bodyCompatible,bodyStack⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousObservedBodyCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousObservedBodyCurrentDraft.admitted_runtime_apply_anonymous_observed_body_entry


namespace SectorLisp.X86.FirmwareAdmittedAnonymousFirstReturnCurrentDraft

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Only ORIGINAL uniform Eval FirstReturn
IH is used after a genuinely constructed finite actualPrefix. Full original Apply
FirstReturn has all12 existential/post/resource/world/model/Compat fields.
Observed is deliberately not manufactured from this constructive result. -/
theorem admitted_runtime_apply_anonymous_first_return_goal_of_body
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit bodyReserve address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest result : Ptr}
    {data : Lisp.State} {events : List BiosEvent}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyExists : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
      input output limit (max 16 bodyReserve) (.cell address) arguments environment result events := by
  intro before parent invariant initial
  obtain ⟨rounds,child,wholePrefix,setup,bodySpare,bodyEntry,middleInvariant,childCompatible,childStack⟩ :=
    FirmwareAdmittedAnonymousBodyFirstPrefixDraft.admitted_runtime_apply_anonymous_body_entry_prefix transport parent invariant initial functionCell tailCell
      bindings currentTail currentBody capacity
  obtain ⟨bodyCount,actual,next,actualEvents,childFirst,childPost,spare,eventSound,worldSound,cpu,bios,compatible⟩ :=
    bodyExists child bodyEntry middleInvariant childCompatible
  have tail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      bodyCount child actual input.eval.world next actualEvents := by
    simpa only [childStack,AssemblyConcrete.runtimePairlis] using childFirst
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      ((6+AssemblyLisp.pairlisInstructionCount rounds+3)+bodyCount) before actual
      input.eval.world next actualEvents := by
    simpa only [List.nil_append] using wholePrefix.append_until tail
  have post := apply_tail_post_compose (apply_body_entry_tail_frame setup bindings) childPost parent.room.upper
  have models := admitted_until_actual_models whole
  exact ⟨(6+AssemblyLisp.pairlisInstructionCount rounds+3)+bodyCount,actual,next,actualEvents,
    whole,post,spare,eventSound,worldSound,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousFirstReturnCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousFirstReturnCurrentDraft.admitted_runtime_apply_anonymous_first_return_goal_of_body


namespace SectorLisp.X86.FirmwareAdmittedAnonymousObservedGoalCurrentDraft

open AssemblyConcrete ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Only the ORIGINAL uniform Eval
Observed IH consumes the actual body SAMEUntil. Full original seven fields
are preserved; models use forward erasure of the ORIGINAL observed run. -/
theorem admitted_runtime_apply_anonymous_observed_goal_of_body
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit bodyReserve address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest result : Ptr}
    {data : Lisp.State} {events : List BiosEvent}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyObserved : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit (max 16 bodyReserve) (.cell address) arguments environment result events := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨rounds,remaining,child,cost,wholePrefix,tail,setup,bodySpare,bodyEntry,middleInvariant,
      childCompatible,childStack⟩ := FirmwareAdmittedAnonymousObservedBodyCurrentDraft.admitted_runtime_apply_anonymous_observed_body_entry transport
    parent invariant initial functionCell tailCell bindings currentTail currentBody capacity observed
  have firstChild : AdmittedBiosUntil Protected
      (fun current => (child.regs .sp).toNat<(current.regs .sp).toNat)
      remaining child actual (runtimePairlis input data).eval.world after actualEvents := by
    simpa only [childStack,AssemblyConcrete.runtimePairlis] using tail
  obtain ⟨childPost,spare,eventSound,worldSound,cpu,bios,compatible⟩ :=
    bodyObserved child bodyEntry middleInvariant childCompatible remaining actual after actualEvents firstChild
  have post := apply_tail_post_compose (apply_body_entry_tail_frame setup bindings) childPost parent.room.upper
  have models := admitted_until_actual_models observed
  exact ⟨post,spare,eventSound,worldSound,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousObservedGoalCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousObservedGoalCurrentDraft.admitted_runtime_apply_anonymous_observed_goal_of_body


namespace SectorLisp.X86.FirmwareAdmittedAnonymousOriginalPairCurrentDraft

open AssemblyConcrete ContextualFirmwareDesignDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Current genuine FirstReturn and
current actual-TEST Observed theorem form the ORIGINAL two goals. The
original uniform child pair, four semantic fetches and capacity remain. -/
theorem admitted_runtime_apply_anonymous_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit bodyReserve address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest result : Ptr}
    {data : Lisp.State} {events : List BiosEvent}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (capacity : data.next<8192)
    (bodyPair : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      (runtimePairlis input data) output limit bodyReserve body extended result events ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
      input output limit (max 16 bodyReserve) (.cell address) arguments environment result events ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit (max 16 bodyReserve) (.cell address) arguments environment result events := by
  exact ⟨FirmwareAdmittedAnonymousFirstReturnCurrentDraft.admitted_runtime_apply_anonymous_first_return_goal_of_body
      transport functionCell tailCell bindings currentTail currentBody capacity bodyPair.1,
    FirmwareAdmittedAnonymousObservedGoalCurrentDraft.admitted_runtime_apply_anonymous_observed_goal_of_body transport functionCell tailCell bindings currentTail
      currentBody capacity bodyPair.2⟩

end SectorLisp.X86.FirmwareAdmittedAnonymousOriginalPairCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousOriginalPairCurrentDraft.admitted_runtime_apply_anonymous_original_goal_pair


namespace SectorLisp.X86.FirmwareAdmittedAnonymousResourcePairCurrentDraft

open AssemblyConcrete ContextualFirmwareDesignDraft

/- NONIMPORT / SOURCE_ONLY_UNCOMPILED. Exact original resource.anonymous
constructor premises and indices. The one child IH is the ORIGINAL uniform
Eval FirstReturn goal, not a successful machine endpoint. Current constructive First and actual-choice Observed consumers both retain
the original resource indices and uniform child pair; no IH is discharged. -/
theorem anonymous_resource_constructor_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : StackPolicy} {limit bodyReserve address : Nat}
    {input output : RuntimeEvalState} {data : Lisp.State}
    {tag functionTail parameters savedBodyTail arguments environment extended ignored bodyTail body rest result : Ptr}
    {events : List BiosEvent}
    (functionCell : AssemblyLisp.fetch input.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch input.eval functionTail=some (parameters,savedBodyTail))
    (bindings : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended)
    (currentTail : AssemblyLisp.fetch (runtimePairlis input data).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (runtimePairlis input data).eval bodyTail=some (body,rest))
    (bodyBudget : SectorLisp.X86.RuntimeEvalResourceBudget policy limit
      (runtimePairlis input data) body extended output result events bodyReserve)
    (capacity : data.next<8192)
    (bodyPair : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      (runtimePairlis input data) output limit bodyReserve body extended result events ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      (runtimePairlis input data) output limit bodyReserve body extended result events) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
      input output limit (max 16 bodyReserve) (.cell address) arguments environment result events ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit (max 16 bodyReserve) (.cell address) arguments environment result events := by
  have originalBudget : SectorLisp.X86.RuntimeApplyResourceBudget policy limit
      input (.cell address) arguments environment output result events (max 16 bodyReserve) :=
    .anonymous functionCell tailCell bindings currentTail currentBody bodyBudget capacity
  exact FirmwareAdmittedAnonymousOriginalPairCurrentDraft.admitted_runtime_apply_anonymous_original_goal_pair
    transport functionCell tailCell bindings currentTail currentBody capacity bodyPair

end SectorLisp.X86.FirmwareAdmittedAnonymousResourcePairCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedAnonymousResourcePairCurrentDraft.anonymous_resource_constructor_original_goal_pair
