import SectorLisp.X86.EvalGcTail
import SectorLisp.X86.GcCollectionBudget

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/- Exact-budget strengthening of the actual GC tail. It retains the proved
padding, real car-first copy run, compaction, every byte/caller frame and all
architectural choices. Recursive evaluator and I/O/world proofs remain separate. -/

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

/-- Starting at Apply's actual return440, all seven padding/partition actions
and the complete proved collection execute. The root, original mark and caller
words are actual register/stack inputs; no desired collection output is assumed.
This is a GC tail theorem, not the unfinished Apply or full evaluator theorem. -/
theorem eval_gc_tail_budget_execution {semantic : AssemblyLisp.EvalState} {st : State}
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
      steps = 16+23*(r.next-semantic.data.next) := by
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
    returned,environment,stackResult,outside,segments,direction,registers,cost⟩ :=
    gc_collection_lisp_refines_budget preparedRep.heap valid.ordered value order preparedCode paddingRun.2.1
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
  refine ⟨r,out,steps,copied,budget_tail_append paddingRun.1 (ArchitectureCore.core_steps_lift trace),represented,outCode,
    outputValid,resultBound,result,tree,logical,agree,allReturned,allEnvironment,allStack,byteFrame,allSegments,
    direction.trans frame.direction,controlFlags.2.1.trans frame.interrupt,controlFlags.2.2.trans frame.trap,?_,?_,cost⟩
  · intro reg notAx notCx notDx notDi notSi notSp
    exact (registers reg notAx notCx notDx notDi notSi notSp).trans (frame.registers reg notDx)
  · intro actual observed
    obtain ⟨middle,prefixRun,suffixRun⟩ := budget_tail_split (n := 7) (m := steps) observed
    have same := paddingRun.2.2.2 middle prefixRun
    cases same
    exact ArchitectureCore.core_trace_exact trace suffixRun

/-- A fixed successful car-first copy run gives the whole actual tail one
common budget and represented output at all allowed current machine states.
All executions at that budget yield the proved complete output state; no
arbitrary language-level GC-order determinism or evaluator IH is assumed. -/
theorem eval_gc_tail_uniform_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {mark symbolEnd : Nat} {p : Ptr} {v : Value}
    {r : CopyResult}
    (copyRun : copy semantic.data.heap mark (v.depth+1) semantic.data.heap semantic.data.next p = some r)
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
    ∃ out : State,
      let heap := C.compactHeap r.heap mark semantic.data.next (r.next-semantic.data.next)
      let next := mark+(r.next-semantic.data.next)
      let relocated := mapPtr (C.renumber mark semantic.data.next) r.root
      ArchitectureCore.Steps (23+23*(r.next-semantic.data.next)) st out ∧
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
      (∀ actual, ArchitectureCore.Steps (23+23*(r.next-semantic.data.next)) st actual → actual = out) := by
  obtain ⟨generated,out,steps,copied,trace,represented,code,outputValid,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,byteFrame,segments,direction,interrupt,trap,registers,allActual,cost⟩ :=
    eval_gc_tail_budget_execution rep valid value order loaded entry cs ss es bx forward root bound
      savedMark stack stackUpper capacity fields floor
  have same : generated = r := Option.some.inj (copied.symm.trans copyRun)
  subst generated
  have budget : 7+steps = 23+23*(r.next-semantic.data.next) := by rw [cost]; omega
  rw [budget] at trace allActual
  exact ⟨out,trace,represented,code,outputValid,resultBound,result,tree,logical,agree,
    returned,environment,stackResult,byteFrame,segments,direction,interrupt,trap,registers,allActual⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_gc_tail_budget_execution
#print axioms SectorLisp.X86.eval_gc_tail_uniform_execution
