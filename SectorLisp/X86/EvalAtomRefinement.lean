import SectorLisp.X86.EvalAtomDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem eval_arch_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

theorem eval_atom_ret_result (st : State) :
    (evalAtomRet st).regs .ax = st.regs .ax ∧
    (evalAtomRet st).ip = loadWord st .ss (st.regs .sp) ∧
    (evalAtomRet st).regs .sp = st.regs .sp+2 ∧
    (evalAtomRet st).memory = st.memory ∧ (evalAtomRet st).segments = st.segments ∧
    (evalAtomRet st).flags.direction = st.flags.direction ∧
    (evalAtomRet st).flags.interrupt = st.flags.interrupt ∧
    (evalAtomRet st).flags.trap = st.flags.trap ∧
    (∀ reg, reg ≠ .sp → (evalAtomRet st).regs reg = st.regs reg) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro reg apart
  change (if reg=.sp then _ else st.regs reg) = _
  exact if_neg apart

private theorem eval_ret_heap {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) : MachineHeap (evalAtomRet st) heap next := by
  refine ⟨represented.ds,represented.capacity,?_,represented.domain,represented.children,?_⟩
  · exact ((eval_atom_ret_result st).2.2.2.2.2.2.2.2 .cx (by decide)).trans represented.frontier
  · intro address car cdr cell
    exact represented.encoded address car cdr cell

/-- For every admitted TEST AF, the NIL data path has the complete actual
return/frame post. The sourcePrefix is read-only and RET genuinely advances SP and
reads its saved word. The semantic heap/atomic view/BP are then retained. -/
theorem eval_nil_post {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (nil : st.regs .ax = 0) (auxiliary : Bool) :
    AssocPost st (evalAtomNil auxiliary st) semantic.data.heap semantic.data.next (.atom 0) := by
  have frame := eval_atom_zero_frame auxiliary st
  have prefixRep := eval_readonly_memory rep frame
  have returned := eval_atom_ret_result (evalAtomZero auxiliary st)
  have result : (evalAtomNil auxiliary st).regs .ax = encodePtr (.atom 0) := by
    have word := returned.1.trans ((congrFun frame.registers .ax).trans nil)
    simpa [evalAtomNil,encodePtr] using word
  have post : AssocPost (evalAtomZero auxiliary st) (evalAtomNil auxiliary st)
      semantic.data.heap semantic.data.next (.atom 0) :=
    ⟨eval_ret_heap prefixRep.heap,result,(by change (0 : Nat) < 32768; decide),returned.2.1,returned.2.2.1,
      returned.2.2.2.1,returned.2.2.2.2.1,
      (fun reg _ _ _ apartSp => returned.2.2.2.2.2.2.2.2 reg apartSp),
      returned.2.2.2.2.2.1,returned.2.2.2.2.2.2.1,returned.2.2.2.2.2.2.2.1⟩
  exact assoc_post_transport (eval_readonly_assoc_frame frame) post

/-- Every actual three-step NIL execution refines the Lisp NIL rule. AF may
vary, so complete CPU state equality is not falsely asserted; the full actual
return/frame post and unchanged evaluator representation hold for every run. -/
theorem eval_nil_actual_refines {effects : AssemblyLisp.PrimitiveEffects}
    {semantic : AssemblyLisp.EvalState} {st out : State} {environment : Ptr}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0)
    (actual : ArchitectureCore.Steps 3 st out) :
    EvalMemoryRep semantic out ∧ AssocPost st out semantic.data.heap semantic.data.next (.atom 0) ∧
      AssemblyLisp.Eval effects semantic (.atom 0) environment semantic (.atom 0) [] := by
  obtain ⟨auxiliary,same⟩ := eval_atom_nil_actual loaded entry nil actual
  cases same
  have post := eval_nil_post rep nil auxiliary
  exact ⟨eval_memory_assoc rep post,post,.nil semantic environment⟩

/-- A real NIL execution exists for each AF choice and has the same semantic
post. Stack/segment conditions explicitly bound the actual word-return read;
the instruction trace comes from consumed fixed code bytes. -/
theorem eval_nil_execution (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} (environment : Ptr)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (nil : st.regs .ax = 0)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∀ auxiliary,
      ArchitectureCore.Steps 3 st (evalAtomNil auxiliary st) ∧
      EvalMemoryRep semantic (evalAtomNil auxiliary st) ∧
      AssocPost st (evalAtomNil auxiliary st) semantic.data.heap semantic.data.next (.atom 0) ∧
      AssemblyLisp.Eval effects semantic (.atom 0) environment semantic (.atom 0) [] := by
  intro auxiliary
  have trace := eval_atom_nil_steps loaded entry nil auxiliary
  have refined := eval_nil_actual_refines (effects := effects) (environment := environment)
    rep loaded entry nil trace
  exact ⟨trace,refined.1,refined.2.1,refined.2.2⟩

private theorem eval_atom_encode_nat {symbol : Nat} (bound : symbol < 32768) :
    (encodePtr (.atom symbol)).toNat = symbol := by
  simp only [encodePtr,BitVec.toNat_ofNat]
  omega

/-- Nonzero symbol evaluation is the real TEST/JZ/JNS sourcePrefix followed by
the complete finite Assoc call. Every TEST AF is covered; source symbol bounds
select the branch, and the exact encoded result comes from actual heap words.
The source semantic state remains unchanged, as required by the Lisp rule. -/
theorem eval_symbol_execution (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {environment result : Ptr}
    (different : symbol ≠ 0) (run : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment result)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∀ auxiliary : Bool, ∃ (out : State) (count : Nat), ArchitectureCore.Steps (3+count) st out ∧
      EvalMemoryRep semantic out ∧ AssocPost st out semantic.data.heap semantic.data.next result ∧
      AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result [] := by
  intro auxiliary
  have symbolBound : symbol < 32768 := bound
  have axBound : (st.regs .ax).toNat < 32768 := by
    rw [keyWord,eval_atom_encode_nat symbolBound]
    exact symbolBound
  have nonzero : st.regs .ax ≠ 0 := by
    intro zero
    have words := congrArg BitVec.toNat (keyWord.symm.trans zero)
    rw [eval_atom_encode_nat symbolBound,show (0 : Word).toNat=0 from by decide] at words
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
  obtain ⟨out,count,trace,outputRep,post,exactTrace⟩ := eval_assoc_execution run prefixRep prefixCode
    sourcePrefix.2 bound ((congrFun frame.registers .ax).trans keyWord)
    ((congrFun frame.registers .dx).trans environmentWord)
    ((congrFun frame.registers .bx).trans bx) prefixEs (frame.direction.trans forward)
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    prefixLower prefixUpper
  exact ⟨out,count,eval_arch_append sourcePrefix.1 trace,outputRep,
    assoc_post_transport (eval_readonly_assoc_frame frame) post,.symbol different run⟩


/-- An observed symbol sourcePrefix is accepted regardless of its actual TEST AF.
For that concrete sourcePrefix there is a complete finite Assoc suffix, and every
architectural execution of that suffix length has the full semantic and caller
post. The suffix length is witnessed by the lookup refinement, not supplied as
an expected-result premise. This does not yet assert one uniform full-Eval cost
for all AF variants or a whole-evaluator termination theorem. -/
theorem eval_symbol_observed_prefix_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st middle : State}
    {symbol : Nat} {environment result : Ptr}
    (different : symbol ≠ 0)
    (run : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment result)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 409) (bound : PtrInHeap semantic.data.next (.atom symbol))
    (keyWord : st.regs .ax = encodePtr (.atom symbol))
    (environmentWord : st.regs .dx = encodePtr environment) (bx : st.regs .bx = 2)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768)
    (observedPrefix : ArchitectureCore.Steps 3 st middle) :
    ∃ count : Nat,
      (∃ out : State, ArchitectureCore.Steps count middle out) ∧
      (∀ out : State, ArchitectureCore.Steps count middle out →
        ArchitectureCore.Steps (3+count) st out ∧
        EvalMemoryRep semantic out ∧
        AssocPost st out semantic.data.heap semantic.data.next result ∧
        AssemblyLisp.Eval effects semantic (.atom symbol) environment semantic result []) := by
  have symbolBound : symbol < 32768 := bound
  have axBound : (st.regs .ax).toNat < 32768 := by
    rw [keyWord,eval_atom_encode_nat symbolBound]
    exact symbolBound
  have nonzero : st.regs .ax ≠ 0 := by
    intro zero
    have words := congrArg BitVec.toNat (keyWord.symm.trans zero)
    rw [eval_atom_encode_nat symbolBound,show (0 : Word).toNat=0 from by decide] at words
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
  obtain ⟨canonical,count,suffix,outputRep,post,exactSuffix⟩ :=
    eval_assoc_execution run prefixRep prefixCode prefixEntry bound
      ((congrFun frame.registers .ax).trans keyWord)
      ((congrFun frame.registers .dx).trans environmentWord)
      ((congrFun frame.registers .bx).trans bx) prefixEs (frame.direction.trans forward)
      ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
      prefixLower prefixUpper
  refine ⟨count,⟨canonical,suffix⟩,?_⟩
  intro out actualSuffix
  have sameOutput : out = canonical := exactSuffix out actualSuffix
  subst out
  exact ⟨eval_arch_append observedPrefix suffix,outputRep,
    assoc_post_transport (eval_readonly_assoc_frame frame) post,.symbol different run⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_atom_ret_result
#print axioms SectorLisp.X86.eval_nil_post
#print axioms SectorLisp.X86.eval_nil_actual_refines
#print axioms SectorLisp.X86.eval_nil_execution
#print axioms SectorLisp.X86.eval_symbol_execution

#print axioms SectorLisp.X86.eval_symbol_observed_prefix_refines
