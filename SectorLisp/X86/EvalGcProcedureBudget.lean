import SectorLisp.X86.EvalGcProcedurePost
import SectorLisp.X86.EvalGcTailBudget

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/- Lift the fixed functional copier result and exact whole-tail budget through
the already established original Eval caller/heap/environment frame. This is
still conditional on the genuine application-to-GC input, not a callee IH. -/

private theorem budget_procedure_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

private theorem budget_procedure_sub_add (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- From an established actual application-to-GC input frame, the whole real
GC tail realizes the original Eval procedure post. Its logical collection and
value are proved by the existing Core trace, not assumed as desired outputs. -/
theorem eval_application_gc_uniform_procedure {input current : AssemblyLisp.EvalState} {before st : State}
    {root environment : Ptr} {v : Value} {symbolEnd : Nat}
    {r : CopyResult}
    (copyRun : copy current.data.heap input.data.next (v.depth+1) current.data.heap current.data.next root = some r)
    (pre : EvalApplicationGcPre input current before st root environment)
    (valid : HeapInvariant current.data.heap current.data.next) (value : Represents current.data.heap root v)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (es : before.segments .es = 0x7c0) (bx : before.regs .bx = 2) (forward : before.flags.direction = false)
    (originalLower : 520 ≤ (before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1) ≤ (st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5 < 32768)
    (capacity : current.data.next+v.cells < 8192)
    (fields : ∀ symbol car cdr, current.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr input.data.next car ∧ OldPtr input.data.next cdr)
    (floor : symbolEnd ≤ (st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ out : State,
      let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
      let next := input.data.next+(r.next-current.data.next)
      let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
      ArchitectureCore.Steps (23+23*(r.next-current.data.next)) st out ∧
      EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated ∧
      PtrInHeap next environment ∧ Represents heap relocated v ∧
      C.HeapCollect input.data.next current.data.heap current.data.next root heap next relocated ∧
      (∀ actual, ArchitectureCore.Steps (23+23*(r.next-current.data.next)) st actual →
        EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated) := by
  have actualSs : st.segments .ss = 0x7c0 := (congrFun pre.segments .ss).trans ss
  obtain ⟨out,trace,represented,code,outputValid,resultBound,result,tree,logical,agree,
    returned,restoredEnvironment,stackResult,byteFrame,segments,direction,interrupt,trap,registers,allActual⟩ :=
    eval_gc_tail_uniform_execution copyRun pre.representation valid value pre.heapOrder pre.code pre.ip
      ((congrFun pre.segments .cs).trans cs) actualSs ((congrFun pre.segments .es).trans es)
      (pre.bx.trans bx) (pre.direction.trans forward) pre.rootWord pre.rootBound pre.savedMark
      stack stackUpper capacity fields floor
  have first := budget_procedure_decrement (before.regs .sp) (by omega)
  have second := budget_procedure_decrement (before.regs .sp-2) (by rw [first]; omega)
  have actualStack : (st.regs .sp).toNat = (before.regs .sp).toNat-4 := by
    rw [pre.stack,second,first]
    omega
  have originalStack : out.regs .sp = before.regs .sp+2 := by
    rw [stackResult,pre.stack,show (6 : Word)=2+2+2 from by decide]
    simp only [← BitVec.add_assoc,budget_procedure_sub_add]
  have originalEnvironment : out.regs .dx = before.regs .dx :=
    restoredEnvironment.trans (pre.savedEnvironment.trans pre.environmentWord.symm)
  have originalReturned : out.ip = loadWord before .ss (before.regs .sp) := returned.trans pre.originalReturn
  have order : input.data.next ≤ input.data.next+(r.next-current.data.next) := by omega
  have post : EvalProcedurePost input
      (AssemblyLisp.collect current (C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next))
        (input.data.next+(r.next-current.data.next))) before out (mapPtr (C.renumber input.data.next current.data.next) r.root) := by
    refine ⟨represented,code,result,resultBound,originalReturned,originalStack,originalEnvironment,
      (registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans pre.bx,
      segments.trans pre.segments,direction.trans pre.direction,interrupt.trans pre.interrupt,trap.trans pre.trap,
      ?_,order,?_⟩
    · intro offset above bounded
      have actualAbove : (st.regs .sp).toNat+2 ≤ offset.toNat := by rw [actualStack]; omega
      exact (eval_gc_tail_caller_word byteFrame segments actualSs actualAbove bounded).trans
        (pre.callerWords offset above bounded)
    · intro address old
      exact (agree address old).trans (pre.oldHeap address old)
  exact ⟨out,trace,post,ptrInHeap_mono order pre.environmentBound,tree,logical,
    fun actual observed => by rw [allActual actual observed]; exact post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_gc_uniform_procedure
