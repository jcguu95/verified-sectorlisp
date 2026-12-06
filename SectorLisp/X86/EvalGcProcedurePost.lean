import SectorLisp.X86.EvalGcTail
import SectorLisp.X86.EvalProcedurePost

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem gc_procedure_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

private theorem gc_procedure_sub_add (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- GC's actual complete byte frame protects every bounded higher caller word. -/
theorem eval_gc_tail_caller_word {st out : State} {mark finalNext depth : Nat}
    (frame : ∀ address, CollectionOutside st mark finalNext depth address → out.memory address = st.memory address)
    (segments : out.segments = st.segments) (ss : st.segments .ss = 0x7c0) {offset : Word}
    (above : (st.regs .sp).toNat+2 ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord out .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := frame (physical (st.segments .ss) offset)
    (Or.inr (Or.inl ⟨by rw [point]; omega,by rw [point]; omega⟩))
  have second := frame (physical (st.segments .ss) offset+1)
    (Or.inr (Or.inl ⟨by rw [next]; omega,by rw [next]; omega⟩))
  unfold loadWord read16
  rw [segments,first,second]

/-- Input frame to GC after the actual Evlis/Apply calls. This contract says
nothing about successful Apply execution; establishing it remains a machine
induction obligation. The original environment and return slot are actual words. -/
structure EvalApplicationGcPre (input current : AssemblyLisp.EvalState) (before entry : State)
    (root environment : Ptr) : Prop where
  representation : EvalMemoryRep current entry
  code : RuntimeCodeLoaded entry
  ip : entry.ip = 440
  rootWord : entry.regs .ax = encodePtr root
  rootBound : PtrInHeap current.data.next root
  savedMark : loadWord entry .ss (entry.regs .sp) = encodeCell input.data.next
  savedEnvironment : loadWord entry .ss (entry.regs .sp+BitVec.ofNat 16 2) = encodePtr environment
  originalReturn : loadWord entry .ss (entry.regs .sp+BitVec.ofNat 16 4) = loadWord before .ss (before.regs .sp)
  environmentWord : before.regs .dx = encodePtr environment
  environmentBound : PtrInHeap input.data.next environment
  stack : entry.regs .sp = before.regs .sp-2-2
  bx : entry.regs .bx = before.regs .bx
  segments : entry.segments = before.segments
  direction : entry.flags.direction = before.flags.direction
  interrupt : entry.flags.interrupt = before.flags.interrupt
  trap : entry.flags.trap = before.flags.trap
  callerWords : ∀ offset : Word, (before.regs .sp).toNat ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord entry .ss offset = loadWord before .ss offset
  heapOrder : input.data.next ≤ current.data.next
  oldHeap : OldAgree input.data.heap current.data.heap input.data.next

/-- From an established actual application-to-GC input frame, the whole real
GC tail realizes the original Eval procedure post. Its logical collection and
value are proved by the existing Core trace, not assumed as desired outputs. -/
theorem eval_application_gc_procedure {input current : AssemblyLisp.EvalState} {before st : State}
    {root environment : Ptr} {v : Value} {symbolEnd : Nat}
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
    ∃ (r : CopyResult) (out : State) (steps : Nat),
      let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
      let next := input.data.next+(r.next-current.data.next)
      let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
      ArchitectureCore.Steps (7+steps) st out ∧
      EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated ∧
      PtrInHeap next environment ∧ Represents heap relocated v ∧
      C.HeapCollect input.data.next current.data.heap current.data.next root heap next relocated ∧
      (∀ actual, ArchitectureCore.Steps (7+steps) st actual →
        EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated) := by
  have actualSs : st.segments .ss = 0x7c0 := (congrFun pre.segments .ss).trans ss
  obtain ⟨r,out,steps,trace,represented,code,outputValid,resultBound,result,tree,logical,agree,
    returned,restoredEnvironment,stackResult,byteFrame,segments,direction,interrupt,trap,registers,allActual⟩ :=
    eval_gc_tail_execution pre.representation valid value pre.heapOrder pre.code pre.ip
      ((congrFun pre.segments .cs).trans cs) actualSs ((congrFun pre.segments .es).trans es)
      (pre.bx.trans bx) (pre.direction.trans forward) pre.rootWord pre.rootBound pre.savedMark
      stack stackUpper capacity fields floor
  have first := gc_procedure_decrement (before.regs .sp) (by omega)
  have second := gc_procedure_decrement (before.regs .sp-2) (by rw [first]; omega)
  have actualStack : (st.regs .sp).toNat = (before.regs .sp).toNat-4 := by
    rw [pre.stack,second,first]
    omega
  have originalStack : out.regs .sp = before.regs .sp+2 := by
    rw [stackResult,pre.stack,show (6 : Word)=2+2+2 from by decide]
    simp only [← BitVec.add_assoc,gc_procedure_sub_add]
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
  exact ⟨r,out,steps,trace,post,ptrInHeap_mono order pre.environmentBound,tree,logical,
    fun actual observed => by rw [allActual actual observed]; exact post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_gc_tail_caller_word
#print axioms SectorLisp.X86.eval_application_gc_procedure
