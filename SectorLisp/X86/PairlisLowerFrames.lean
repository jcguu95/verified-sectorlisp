import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.PairlisIteration

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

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
