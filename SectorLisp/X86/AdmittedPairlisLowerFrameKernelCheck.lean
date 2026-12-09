import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.PairlisRefinement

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

/-- The actual 23-instruction body protects the same limit through both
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
