import SectorLisp.X86.AssocMachine
import SectorLisp.X86.AssemblyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

structure AssocPre (st : State) (heap : Heap) (next : Nat) (key environment : Ptr) : Prop where
  heapRep : MachineHeap st heap next
  code : RuntimeCodeLoaded st
  entry : st.ip = 376
  keyBound : PtrInHeap next key
  keyWord : st.regs .ax = encodePtr key
  environmentWord : st.regs .si = encodePtr environment
  bx : st.regs .bx = 2
  es : st.segments .es = st.segments .ds
  forward : st.flags.direction = false
  cs : st.segments .cs = 0x7c0
  ss : st.segments .ss = 0x7c0
  stackLower : 512 ≤ (st.regs .sp).toNat
  stackUpper : (st.regs .sp).toNat+1 < 32768

/-- Exact heap-aware result and complete read-only/caller frame of a finite
assembly lookup. The result retains encoded pointer identity. The return IP
is the actual input stack word; no expected Lisp result is part of an opcode. -/
structure AssocPost (before out : State) (heap : Heap) (next : Nat) (result : Ptr) : Prop where
  heapRep : MachineHeap out heap next
  resultWord : out.regs .ax = encodePtr result
  resultBound : PtrInHeap next result
  returned : out.ip = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .si → reg ≠ .sp →
    out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem assoc_full_append {n m : Nat} {st middle out : State}
    (first : FullCore.Steps n st middle) (second : FullCore.Steps m middle out) :
    FullCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FullCore.Steps.succ instruction (ih second)

private theorem assoc_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments)
    (frontier : after.regs .cx = before.regs .cx) : MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans represented.ds,represented.capacity,
    frontier.trans represented.frontier,represented.domain,represented.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using represented.encoded address car cdr cell

private theorem assoc_code_frame {before after : State} (loaded : RuntimeCodeLoaded before)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [memory,segments] using loaded i bound

private theorem assoc_branch_register (st : State) (reg : Reg) :
    (assoc4 st).regs reg = (assoc3 st).regs reg := by
  unfold assoc4
  simp only [assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute]
  split <;> rfl

private theorem assoc_cell_words {st : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap st heap next) {pointer car cdr : Ptr}
    (cell : Lisp.fetch heap pointer = some (car,cdr)) :
    (PtrInHeap next car ∧ PtrInHeap next cdr) ∧
      MachineCell st (encodePtr pointer) (encodePtr car) (encodePtr cdr) := by
  cases pointer with
  | atom symbol => cases cell
  | cell address =>
    exact ⟨represented.children address car cdr cell,represented.encoded address car cdr cell⟩

private theorem assoc_next_pre {before after : State} {heap : Heap} {next : Nat}
    {key environment tail : Ptr} (pre : AssocPre before heap next key environment)
    (frame : AssocLoopFrame before after) (entry : after.ip = 376)
    (environmentWord : after.regs .si = encodePtr tail) : AssocPre after heap next key tail := by
  refine ⟨assoc_heap_frame pre.heapRep frame.memory frame.segments
      (frame.registers .cx (by decide) (by decide)),
    assoc_code_frame pre.code frame.memory frame.segments,entry,pre.keyBound,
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

/-- A completed suffix carries its full caller frame back across an actual
read-only iteration (or entry MOV). In particular, RET still reads the original
caller stack word because the preceding steps preserved SS, SP and all RAM. -/
theorem assoc_post_transport {before middle out : State} {heap : Heap} {next : Nat} {result : Ptr}
    (frame : AssocLoopFrame before middle) (post : AssocPost middle out heap next result) :
    AssocPost before out heap next result := by
  have saved : loadWord middle .ss (middle.regs .sp) = loadWord before .ss (before.regs .sp) := by
    unfold loadWord
    rw [frame.memory,frame.segments,frame.registers .sp (by decide) (by decide)]
  refine ⟨post.heapRep,post.resultWord,post.resultBound,post.returned.trans saved,?_,
    post.memory.trans frame.memory,post.segments.trans frame.segments,?_,
    post.direction.trans frame.direction,post.interrupt.trans frame.interrupt,
    post.trap.trans frame.trap⟩
  · rw [post.stack,frame.registers .sp (by decide) (by decide)]
  · intro reg apartAx apartDi apartSi apartSp
    exact (post.registers reg apartAx apartDi apartSi apartSp).trans
      (frame.registers reg apartDi apartSi)

/-- Finite lookup-found derivations refine to every real miss iteration and
the actual hit suffix. There is no synthetic NIL stop or successful-machine-
step assumption. Heap/stack bounds come from the input representation. -/
theorem assoc_loop_refines {heap : Heap} {next : Nat} {key environment result : Ptr} {st : State}
    (run : AssemblyLisp.Assoc heap key environment result)
    (pre : AssocPre st heap next key environment) :
    ∃ (out : State) (count : Nat), FullCore.Steps count st out ∧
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
    have hitCode := assoc_code_frame pre.code frame.memory frame.segments
    have hitHeap := assoc_heap_frame pre.heapRep frame.memory frame.segments
      (frame.registers .cx (by decide) (by decide))
    have fields := assoc_cell_words pre.heapRep bindingCell
    have valueWord : loadWord (assoc4 st) .ds ((assoc4 st).regs .di) = encodePtr result := by
      unfold loadWord
      rw [frame.memory,frame.segments,assoc_branch_register st .di,comparison.2.2.1]
      exact fields.2.2
    have returned := assoc_finish_result (assoc4 st)
    have outputHeap := assoc_heap_frame hitHeap returned.2.2.2.1 returned.2.2.2.2.1
      (returned.2.2.2.2.2.2.2.2 .cx (by decide) (by decide))
    have post : AssocPost (assoc4 st) (assocFinish3 (assoc4 st)) heap next result :=
      ⟨outputHeap,returned.1.trans valueWord,fields.1.2,returned.2.1,returned.2.2.1,
        returned.2.2.2.1,returned.2.2.2.2.1,
        (fun reg apartAx _ _ apartSp => returned.2.2.2.2.2.2.2.2 reg apartAx apartSp),
        returned.2.2.2.2.2.1,returned.2.2.2.2.2.2.1,returned.2.2.2.2.2.2.2.1⟩
    exact ⟨assocFinish3 (assoc4 st),7,
      assoc_full_append (assoc_loop_steps pre.code pre.entry) (assoc_finish_steps hitCode hitIp),
      assoc_post_transport frame post⟩
  | @miss environment binding tail other value result environmentCell bindingCell different tailRun ih =>
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 st).flags.zero = false := by
      cases flag : (assoc3 st).flags.zero with
      | false => exact flag
      | true => exact False.elim (different (comparison.2.2.2.mp flag))
    have frame := assoc_loop_frame st
    have nextIp : (assoc4 st).ip = 376 := by
      rw [assoc_loop_ip pre.entry,zero]
      rfl
    have nextEnvironment := (assoc_branch_register st .si).trans comparison.2.1
    have nextPre := assoc_next_pre pre frame nextIp nextEnvironment
    obtain ⟨out,count,trace,post⟩ :
        ∃ (out : State) (count : Nat), FullCore.Steps count (assoc4 st) out ∧
          AssocPost (assoc4 st) out heap next result := by
      apply ih
      exact nextPre
    exact ⟨out,4+count,assoc_full_append (assoc_loop_steps pre.code pre.entry) trace,
      assoc_post_transport frame post⟩

private theorem assoc_enter_frame (st : State) : AssocLoopFrame st (assocEnter st) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apartDi apartSi
  cases reg <;> simp_all [assocEnter,assocSiteInstruction,FullCore.execute,
    SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp]

/-- Actual entry MOV, finite lookup loop, immediate CMP/value load and RET
refine the assembly's lookup-found relation, retaining the complete post.
No cached BP meaning is imposed: its raw word is preserved by the registers
frame. The bounds explicitly exclude unsupported word-transfer wrap. -/
theorem assoc_refines {st : State} {heap : Heap} {next : Nat} {key environment result : Ptr}
    (run : AssemblyLisp.Assoc heap key environment result)
    (represented : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 374) (keyBound : PtrInHeap next key)
    (keyWord : st.regs .ax = encodePtr key) (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∃ (out : State) (count : Nat), FullCore.Steps count st out ∧ AssocPost st out heap next result := by
  have frame := assoc_enter_frame st
  have pre : AssocPre (assocEnter st) heap next key environment := by
    refine ⟨assoc_heap_frame represented frame.memory frame.segments
        (frame.registers .cx (by decide) (by decide)),
      assoc_code_frame loaded frame.memory frame.segments,?_,keyBound,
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
  obtain ⟨out,count,trace,post⟩ := assoc_loop_refines run pre
  exact ⟨out,count+1,.succ (assoc_site_step loaded .enter entry) trace,
    assoc_post_transport frame post⟩

/-- Both existence and all-choice exactness hold in the extended instruction
model. The finite trace count is unchanged, and the full heap-aware post is
retained for the caller's subsequent evaluator operation. -/
theorem assoc_architecture_refines {st : State} {heap : Heap} {next : Nat} {key environment result : Ptr}
    (run : AssemblyLisp.Assoc heap key environment result)
    (represented : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 374) (keyBound : PtrInHeap next key)
    (keyWord : st.regs .ax = encodePtr key) (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∃ (out : State) (count : Nat), ArchitectureCore.Steps count st out ∧
      AssocPost st out heap next result ∧
      (∀ actual, ArchitectureCore.Steps count st actual → actual=out) := by
  obtain ⟨out,count,trace,post⟩ := assoc_refines run represented loaded entry keyBound keyWord
    environmentWord bx es forward cs ss stackLower stackUpper
  exact ⟨out,count,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),post,
    (fun _ actual => ArchitectureCore.full_trace_exact trace actual)⟩

/-- The lookup changes neither semantic heap/symbol fields nor the raw BP
cache. These facts follow from the complete actual RAM/register frame, rather
than an assumed semantic no-op postcondition on the lookup instruction. -/
theorem eval_memory_assoc {semantic : AssemblyLisp.EvalState} {st out : State} {result : Ptr}
    (rep : EvalMemoryRep semantic st)
    (post : AssocPost st out semantic.data.heap semantic.data.next result) :
    EvalMemoryRep semantic out := by
  refine ⟨post.heapRep,?_,?_⟩
  · apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun post.segments .ds)
    · intro symbol car cdr defined distance field
      rw [post.memory]
    · intro symbol car cdr defined
      exact (rep.atomic symbol car cdr defined).2.1
  · exact (post.registers .bp (by decide) (by decide) (by decide) (by decide)).trans rep.cache

/-- A semantic association result is read back from real memory at the exact
encoded pointer, with the unchanged evaluator representation available to the
next operation. The full caller/frame post and all-choice exactness survive
this bridge; it is still independent of the pending READ/PRINT interfaces. -/
theorem eval_assoc_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {key environment result : Ptr}
    (run : AssemblyLisp.Assoc semantic.data.heap key environment result)
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 374) (keyBound : PtrInHeap semantic.data.next key)
    (keyWord : st.regs .ax = encodePtr key) (environmentWord : st.regs .dx = encodePtr environment)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (stackLower : 512 ≤ (st.regs .sp).toNat)
    (stackUpper : (st.regs .sp).toNat+1 < 32768) :
    ∃ (out : State) (count : Nat), ArchitectureCore.Steps count st out ∧
      EvalMemoryRep semantic out ∧ AssocPost st out semantic.data.heap semantic.data.next result ∧
      (∀ actual, ArchitectureCore.Steps count st actual → actual=out) := by
  obtain ⟨out,count,trace,post,exactTrace⟩ := assoc_architecture_refines run rep.heap loaded entry
    keyBound keyWord environmentWord bx es forward cs ss stackLower stackUpper
  exact ⟨out,count,trace,eval_memory_assoc rep post,post,exactTrace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.assoc_post_transport
#print axioms SectorLisp.X86.assoc_loop_refines
#print axioms SectorLisp.X86.assoc_refines
#print axioms SectorLisp.X86.assoc_architecture_refines
#print axioms SectorLisp.X86.eval_memory_assoc
#print axioms SectorLisp.X86.eval_assoc_execution
