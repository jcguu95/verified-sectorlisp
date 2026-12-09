import SectorLisp.X86.AssocRefinement
import SectorLisp.X86.EvalAtomRefinement
import SectorLisp.X86.EvalProcedurePost

namespace SectorLisp.AssemblyLisp

/-- Number of actual miss iterations in an existing finite lookup derivation.
This adds a cost index without adding a NIL stop or changing lookup precedence. -/
inductive AssocCount (heap : Heap) (key : Ptr) : Ptr → Ptr → Nat → Prop where
  | hit {environment binding tail value} :
      Lisp.fetch heap environment = some (binding,tail) →
      Lisp.fetch heap binding = some (key,value) →
      AssocCount heap key environment value 0
  | miss {environment binding tail other value result} {misses : Nat} :
      Lisp.fetch heap environment = some (binding,tail) →
      Lisp.fetch heap binding = some (other,value) → key ≠ other →
      AssocCount heap key tail result misses →
      AssocCount heap key environment result (misses+1)

theorem assoc_count_of_semantics {heap : Heap} {key environment result : Ptr}
    (run : Assoc heap key environment result) :
    ∃ misses, AssocCount heap key environment result misses := by
  induction run with
  | hit environmentCell bindingCell => exact ⟨0,.hit environmentCell bindingCell⟩
  | miss environmentCell bindingCell different tail ih =>
    obtain ⟨misses,counted⟩ := ih
    exact ⟨misses+1,.miss environmentCell bindingCell different counted⟩

theorem assoc_count_semantics {heap : Heap} {key environment result : Ptr} {misses : Nat}
    (run : AssocCount heap key environment result misses) : Assoc heap key environment result := by
  induction run with
  | hit environmentCell bindingCell => exact .hit environmentCell bindingCell
  | miss environmentCell bindingCell different tail ih =>
    exact .miss environmentCell bindingCell different ih

end SectorLisp.AssemblyLisp

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem budget_assoc_full_append {n m : Nat} {st middle out : State}
    (first : FullCore.Steps n st middle) (second : FullCore.Steps m middle out) :
    FullCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FullCore.Steps.succ instruction (ih second)

private theorem budget_assoc_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments)
    (frontier : after.regs .cx = before.regs .cx) : MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans represented.ds,represented.capacity,
    frontier.trans represented.frontier,represented.domain,represented.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using represented.encoded address car cdr cell

private theorem budget_assoc_code_frame {before after : State} (loaded : RuntimeCodeLoaded before)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [memory,segments] using loaded i bound

private theorem budget_assoc_branch_register (st : State) (reg : Reg) :
    (assoc4 st).regs reg = (assoc3 st).regs reg := by
  unfold assoc4
  simp only [assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute]
  split <;> rfl

private theorem budget_assoc_cell_words {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) {pointer car cdr : Ptr}
    (cell : Lisp.fetch heap pointer = some (car,cdr)) :
    (PtrInHeap next car ∧ PtrInHeap next cdr) ∧
      MachineCell st (encodePtr pointer) (encodePtr car) (encodePtr cdr) := by
  cases pointer with
  | atom symbol => cases cell
  | cell address =>
    exact ⟨represented.children address car cdr cell,represented.encoded address car cdr cell⟩

private theorem budget_assoc_next_pre {before after : State} {heap : Heap} {next : Nat}
    {key environment tail : Ptr} (pre : AssocPre before heap next key environment)
    (frame : AssocLoopFrame before after) (entry : after.ip = 376)
    (environmentWord : after.regs .si = encodePtr tail) : AssocPre after heap next key tail := by
  refine ⟨budget_assoc_heap_frame pre.heapRep frame.memory frame.segments
      (frame.registers .cx (by decide) (by decide)),
    budget_assoc_code_frame pre.code frame.memory frame.segments,entry,pre.keyBound,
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

theorem assoc_count_loop_refines {heap : Heap} {next : Nat} {key environment result : Ptr} {misses : Nat} {st : State}
    (run : AssemblyLisp.AssocCount heap key environment result misses)
    (pre : AssocPre st heap next key environment) :
    ∃ out : State, FullCore.Steps (4*misses+7) st out ∧
      AssocPost st out heap next result := by
  induction run generalizing st with
  | @hit environment binding tail result environmentCell bindingCell =>
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 st).flags.zero = true := comparison.2.2.2.mpr rfl
    have frame := assoc_loop_frame st
    have hitIp : (assoc4 st).ip = 383 := by
      rw [assoc_loop_ip pre.entry,zero]
      rfl
    have hitCode := budget_assoc_code_frame pre.code frame.memory frame.segments
    have hitHeap := budget_assoc_heap_frame pre.heapRep frame.memory frame.segments
      (frame.registers .cx (by decide) (by decide))
    have fields := budget_assoc_cell_words pre.heapRep bindingCell
    have valueWord : loadWord (assoc4 st) .ds ((assoc4 st).regs .di) = encodePtr result := by
      unfold loadWord
      rw [frame.memory,frame.segments,budget_assoc_branch_register st .di,comparison.2.2.1]
      exact fields.2.2
    have returned := assoc_finish_result (assoc4 st)
    have outputHeap := budget_assoc_heap_frame hitHeap returned.2.2.2.1 returned.2.2.2.2.1
      (returned.2.2.2.2.2.2.2.2 .cx (by decide) (by decide))
    have post : AssocPost (assoc4 st) (assocFinish3 (assoc4 st)) heap next result :=
      ⟨outputHeap,returned.1.trans valueWord,fields.1.2,returned.2.1,returned.2.2.1,
        returned.2.2.2.1,returned.2.2.2.2.1,
        (fun reg apartAx _ _ apartSp => returned.2.2.2.2.2.2.2.2 reg apartAx apartSp),
        returned.2.2.2.2.2.1,returned.2.2.2.2.2.2.1,returned.2.2.2.2.2.2.2.1⟩
    refine ⟨assocFinish3 (assoc4 st),?_,assoc_post_transport frame post⟩
    simpa only [Nat.mul_zero,Nat.zero_add] using
      budget_assoc_full_append (assoc_loop_steps pre.code pre.entry) (assoc_finish_steps hitCode hitIp)
  | @miss environment binding tail other value result misses environmentCell bindingCell different tailRun ih =>
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 st).flags.zero = false := by
      cases flag : (assoc3 st).flags.zero with
      | false => rfl
      | true => exact False.elim (different (comparison.2.2.2.mp flag))
    have frame := assoc_loop_frame st
    have nextIp : (assoc4 st).ip = 376 := by
      rw [assoc_loop_ip pre.entry,zero]
      rfl
    have nextEnvironment := (budget_assoc_branch_register st .si).trans comparison.2.1
    have nextPre := budget_assoc_next_pre pre frame nextIp nextEnvironment
    obtain ⟨out,trace,post⟩ :
        ∃ out : State, FullCore.Steps (4*misses+7) (assoc4 st) out ∧
          AssocPost (assoc4 st) out heap next result := by
      apply ih
      exact nextPre
    refine ⟨out,?_,assoc_post_transport frame post⟩
    simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      budget_assoc_full_append (assoc_loop_steps pre.code pre.entry) trace

private theorem budget_assoc_enter_frame (st : State) : AssocLoopFrame st (assocEnter st) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apartDi apartSi
  cases reg <;> simp_all [assocEnter,assocSiteInstruction,FullCore.execute,
    SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp]

theorem assoc_count_refines {st : State} {heap : Heap} {next : Nat} {key environment result : Ptr} {misses : Nat}
    (run : AssemblyLisp.AssocCount heap key environment result misses)
    (represented : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 374) (keyBound : PtrInHeap next key)
    (keyWord : st.regs .ax = encodePtr key) (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∃ out : State, FullCore.Steps (4*misses+8) st out ∧ AssocPost st out heap next result := by
  have frame := budget_assoc_enter_frame st
  have pre : AssocPre (assocEnter st) heap next key environment := by
    refine ⟨budget_assoc_heap_frame represented frame.memory frame.segments
        (frame.registers .cx (by decide) (by decide)),
      budget_assoc_code_frame loaded frame.memory frame.segments,?_,keyBound,
      (frame.registers .ax (by decide) (by decide)).trans keyWord,?_,
      (frame.registers .bx (by decide) (by decide)).trans bx,?_,frame.direction.trans forward,
      (congrFun frame.segments .cs).trans cs,(congrFun frame.segments .ss).trans ss,?_,?_⟩
    · simp [assocEnter,assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute,
        readOperand,writeOperand,setReg,setIp,entry]
    · change st.regs .dx = encodePtr environment
      exact environmentWord
    · rw [frame.segments]
      exact es
    · rw [frame.registers .sp (by decide) (by decide)]
      exact stackLower
    · rw [frame.registers .sp (by decide) (by decide)]
      exact stackUpper
  obtain ⟨out,trace,post⟩ := assoc_count_loop_refines run pre
  refine ⟨out,?_,assoc_post_transport frame post⟩
  simpa only [show (4*misses+7)+1=4*misses+8 from by omega] using
    FullCore.Steps.succ (assoc_site_step loaded .enter entry) trace

theorem assoc_count_architecture_refines {st : State} {heap : Heap} {next : Nat} {key environment result : Ptr} {misses : Nat}
    (run : AssemblyLisp.AssocCount heap key environment result misses)
    (represented : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 374) (keyBound : PtrInHeap next key)
    (keyWord : st.regs .ax = encodePtr key) (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∃ out : State, ArchitectureCore.Steps (4*misses+8) st out ∧
      AssocPost st out heap next result ∧
      (∀ actual, ArchitectureCore.Steps (4*misses+8) st actual → actual=out) := by
  obtain ⟨out,trace,post⟩ := assoc_count_refines run represented loaded entry keyBound keyWord
    environmentWord bx es forward cs ss stackLower stackUpper
  exact ⟨out,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),post,
    (fun _ actual => ArchitectureCore.full_trace_exact trace actual)⟩

theorem eval_assoc_count_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {key environment result : Ptr} {misses : Nat}
    (run : AssemblyLisp.AssocCount semantic.data.heap key environment result misses)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 374) (keyBound : PtrInHeap semantic.data.next key)
    (keyWord : st.regs .ax = encodePtr key) (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∃ out : State, ArchitectureCore.Steps (4*misses+8) st out ∧
      EvalMemoryRep semantic out ∧ AssocPost st out semantic.data.heap semantic.data.next result ∧
      (∀ actual, ArchitectureCore.Steps (4*misses+8) st actual → actual=out) := by
  obtain ⟨out,trace,post,exactTrace⟩ := assoc_count_architecture_refines run rep.heap loaded entry
    keyBound keyWord environmentWord bx es forward cs ss stackLower stackUpper
  exact ⟨out,trace,eval_memory_assoc rep post,post,exactTrace⟩

private theorem budget_eval_arch_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem budget_eval_atom_encode_nat {symbol : Nat} (bound : symbol < 32768) :
    (encodePtr (.atom symbol)).toNat = symbol := by
  simp only [encodePtr,BitVec.toNat_ofNat]
  omega

theorem eval_symbol_count_execution (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol misses : Nat} {environment result : Ptr}
    (different : symbol ≠ 0) (run : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment result misses)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∀ auxiliary : Bool, ∃ out : State, ArchitectureCore.Steps (4*misses+11) st out ∧
      EvalMemoryRep semantic out ∧ AssocPost st out semantic.data.heap semantic.data.next result ∧
      AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result [] := by
  intro auxiliary
  have symbolBound : symbol < 32768 := bound
  have axBound : (st.regs .ax).toNat < 32768 := by
    rw [keyWord,budget_eval_atom_encode_nat symbolBound]
    exact symbolBound
  have nonzero : st.regs .ax ≠ 0 := by
    intro zero
    have words := congrArg BitVec.toNat (keyWord.symm.trans zero)
    rw [budget_eval_atom_encode_nat symbolBound,show (0 : Word).toNat=0 from by decide] at words
    exact different words
  have sourcePrefix := eval_atom_symbol_steps loaded entry nonzero axBound auxiliary
  have frame := eval_atom_symbol_frame auxiliary st
  have prefixRep := eval_readonly_memory rep frame
  have prefixCode : RuntimeCodeLoaded (evalAtomSymbol auxiliary st) := by
    intro i upper
    simpa [frame.memory,frame.segments] using loaded i upper
  have prefixEs : (evalAtomSymbol auxiliary st).segments .es =
      (evalAtomSymbol auxiliary st).segments .ds := by
    rw [frame.segments]
    exact es
  have prefixLower : 512 ≤ ((evalAtomSymbol auxiliary st).regs .sp).toNat := by
    rw [frame.registers]
    exact stackLower
  have prefixUpper : ((evalAtomSymbol auxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [frame.registers]
    exact stackUpper
  obtain ⟨out,trace,outputRep,post,exactTrace⟩ := eval_assoc_count_execution run prefixRep prefixCode
    sourcePrefix.2 bound ((congrFun frame.registers .ax).trans keyWord)
    ((congrFun frame.registers .dx).trans environmentWord)
    ((congrFun frame.registers .bx).trans bx) prefixEs (frame.direction.trans forward)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    prefixLower prefixUpper
  refine ⟨out,?_,outputRep,assoc_post_transport (eval_readonly_assoc_frame frame) post,
    .symbol different (AssemblyLisp.assoc_count_semantics run)⟩
  simpa only [show 3+(4*misses+8)=4*misses+11 from by omega] using
    budget_eval_arch_append sourcePrefix.1 trace


theorem eval_symbol_count_observed_prefix_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st middle : State}
    {symbol misses : Nat} {environment result : Ptr}
    (different : symbol ≠ 0)
    (run : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment result misses)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768)
    (observedPrefix : ArchitectureCore.Steps 3 st middle) :
    (∃ out : State, ArchitectureCore.Steps (4*misses+8) middle out) ∧
      (∀ out : State, ArchitectureCore.Steps (4*misses+8) middle out →
        ArchitectureCore.Steps (4*misses+11) st out ∧
        EvalMemoryRep semantic out ∧
        AssocPost st out semantic.data.heap semantic.data.next result ∧
        AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result []) := by
  have symbolBound : symbol < 32768 := bound
  have axBound : (st.regs .ax).toNat < 32768 := by
    rw [keyWord,budget_eval_atom_encode_nat symbolBound]
    exact symbolBound
  have nonzero : st.regs .ax ≠ 0 := by
    intro zero
    have words := congrArg BitVec.toNat (keyWord.symm.trans zero)
    rw [budget_eval_atom_encode_nat symbolBound,show (0 : Word).toNat=0 from by decide] at words
    exact different words
  obtain ⟨auxiliary,samePrefix,prefixEntry⟩ :=
    eval_atom_symbol_actual loaded entry nonzero axBound observedPrefix
  cases samePrefix
  have frame := eval_atom_symbol_frame auxiliary st
  have prefixRep := eval_readonly_memory rep frame
  have prefixCode : RuntimeCodeLoaded (evalAtomSymbol auxiliary st) := by
    intro i upper
    simpa [frame.memory,frame.segments] using loaded i upper
  have prefixEs : (evalAtomSymbol auxiliary st).segments .es =
      (evalAtomSymbol auxiliary st).segments .ds := by
    rw [frame.segments]
    exact es
  have prefixLower : 512 ≤ ((evalAtomSymbol auxiliary st).regs .sp).toNat := by
    rw [frame.registers]
    exact stackLower
  have prefixUpper : ((evalAtomSymbol auxiliary st).regs .sp).toNat+1 < 32768 := by
    rw [frame.registers]
    exact stackUpper
  obtain ⟨canonical,suffix,outputRep,post,exactSuffix⟩ :=
    eval_assoc_count_execution run prefixRep prefixCode prefixEntry bound
      ((congrFun frame.registers .ax).trans keyWord)
      ((congrFun frame.registers .dx).trans environmentWord)
      ((congrFun frame.registers .bx).trans bx) prefixEs (frame.direction.trans forward)
      ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
      prefixLower prefixUpper
  refine ⟨⟨canonical,suffix⟩,?_⟩
  intro out actualSuffix
  have sameOutput : out = canonical := exactSuffix out actualSuffix
  subst out
  refine ⟨?_,outputRep,assoc_post_transport (eval_readonly_assoc_frame frame) post,
    .symbol different (AssemblyLisp.assoc_count_semantics run)⟩
  simpa only [show 3+(4*misses+8)=4*misses+11 from by omega] using
    budget_eval_arch_append observedPrefix suffix

private theorem budget_arch_split {n m : Nat} {before out : State}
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

/-- A finite semantic lookup yields one budget for all actual symbol Eval
prefixes. The common procedure post preserves the original caller return,
heap and environment. This is a symbol base case, not full evaluator or IO
conformance; neither a successful machine result nor chosen AF is a premise. -/
theorem eval_symbol_uniform_procedure (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol misses : Nat} {environment result : Ptr}
    (different : symbol ≠ 0) (run : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment result misses)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+1 < 32768)  :
    (∀ auxiliary : Bool, ∃ out : State, ArchitectureCore.Steps (4*misses+11) st out ∧
      EvalProcedurePost semantic semantic st out result ∧
      AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result []) ∧
    (∀ actual, ArchitectureCore.Steps (4*misses+11) st actual →
      EvalProcedurePost semantic semantic st actual result ∧
      AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result []) := by
  constructor
  · intro auxiliary
    obtain ⟨out,trace,outputRep,post,semantics⟩ := eval_symbol_count_execution effects different run
      rep loaded entry bound keyWord environmentWord bx es forward cs ss stackLower stackUpper auxiliary
    exact ⟨out,trace,eval_readonly_procedure_post loaded post outputRep,semantics⟩
  · intro actual observed
    have decomposed : ArchitectureCore.Steps (3+(4*misses+8)) st actual := by
      simpa only [show 4*misses+11=3+(4*misses+8) from by omega] using observed
    obtain ⟨middle,prefixRun,suffixRun⟩ := budget_arch_split (n := 3) (m := 4*misses+8) decomposed
    have refined := eval_symbol_count_observed_prefix_refines effects different run rep loaded entry
      bound keyWord environmentWord bx es forward cs ss stackLower stackUpper prefixRun
    obtain ⟨trace,outputRep,post,semantics⟩ := refined.2 actual suffixRun
    exact ⟨eval_readonly_procedure_post loaded post outputRep,semantics⟩

end SectorLisp.X86

#print axioms SectorLisp.AssemblyLisp.assoc_count_of_semantics
#print axioms SectorLisp.AssemblyLisp.assoc_count_semantics
#print axioms SectorLisp.X86.assoc_count_loop_refines
#print axioms SectorLisp.X86.assoc_count_refines

#print axioms SectorLisp.X86.assoc_count_architecture_refines
#print axioms SectorLisp.X86.eval_assoc_count_execution
#print axioms SectorLisp.X86.eval_symbol_count_execution
#print axioms SectorLisp.X86.eval_symbol_count_observed_prefix_refines

#print axioms SectorLisp.X86.eval_symbol_uniform_procedure
