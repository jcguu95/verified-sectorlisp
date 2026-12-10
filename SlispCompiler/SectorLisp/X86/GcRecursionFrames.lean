import SectorLisp.X86.GcFinish
import SectorLisp.X86.GcFootprint

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The only byte intervals that recursive GC may modify: its bounded call
stack and its growing scratch frontier. Retained strings below the stack floor,
caller bytes, old/source cells, and RAM beyond the final frontier are outside. -/
def GcOutside (st : State) (initialNext finalNext depth : Nat) (p : Address) : Prop :=
  p.toNat < 31744+((st.regs .sp).toNat-4*depth) ∨
  (31744+(st.regs .sp).toNat ≤ p.toNat ∧ p.toNat < 64512+4*initialNext) ∨
  64512+4*finalNext ≤ p.toNat

/-- The recursive machine interface keeps the source logical root separate from
the returned preadjusted word. Every field is an observable state/heap fact;
the logical copier run belongs in the refinement theorem, not as an opcode. -/
structure GcPost (st out : State) (mark base initialNext depth : Nat) (r : CopyResult) (steps : Nat) : Prop where
  trace : Steps steps st out
  nextLower : initialNext ≤ r.next
  heap : StagedHeap out r.heap mark base r.next
  code : RuntimeCodeLoaded out
  root : out.regs .ax = encodeGcPtr mark base r.root
  rootBound : PtrInHeap r.next r.root
  rootAllowed : C.Allowed mark base r.next r.root
  sp : out.regs .sp = st.regs .sp+2
  returned : out.ip = loadWord st .ss (st.regs .sp)
  registers : ∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → reg ≠ .cx → out.regs reg = st.regs reg
  segments : out.segments = st.segments
  direction : out.flags.direction = st.flags.direction
  outsideBytes : ∀ p : Address, GcOutside st initialNext r.next depth p → out.memory p=st.memory p

/-- A source atom or retained old cell takes the actual four-instruction path.
It returns the original stack word and leaves every RAM byte unchanged. -/
theorem gc_old_runtime_post {st : State} {h : Heap} {mark base next depth : Nat}
    (heap : StagedHeap st h mark base next) (loaded : RuntimeCodeLoaded st) (entry : st.ip=304)
    {p : Ptr} (bound : PtrInHeap base p) (old : OldPtr mark p)
    (root : st.regs .di=encodePtr p) (dx : st.regs .dx=encodeCell mark) :
    GcPost st (gcStop4 st) mark base next depth ⟨h,next,p⟩ 4 := by
  have capacity : base < 8192 := by have := heap.capacity; have := heap.lower; omega
  have test : (st.regs .di).toNat < (st.regs .dx).toNat := by
    rw [root,dx]
    exact (gc_unsigned_test capacity heap.order bound).2 old
  have memory := gc_stop_memory test
  have segments := gc_stop_segments test
  have heapOut := stagedHeap_frame heap (congrFun segments .ds) memory (gc_stop_registers test .cx)
  have codeOut : RuntimeCodeLoaded (gcStop4 st) := by
    intro i hi
    change ((gcStop4 st).memory (physical ((gcStop4 st).segments .cs) (BitVec.ofNat 16 i))).toNat=binaryByte i
    rw [memory,segments]
    exact loaded i hi
  refine ⟨gc_stop_runtime_steps loaded entry test,Nat.le_refl _,heapOut,codeOut,?_,
    ptrInHeap_mono heap.lower bound,?_,gc_stop_registers test .sp,
    gc_stop_return test,?_,segments,?_,?_⟩
  · rw [gc_stop_registers test .ax,root,encodeGcPtr_old old]
  · cases p with
    | atom => trivial
    | cell a => exact Or.inl old
  · intro reg ax di sp cx
    cases reg <;> simp_all [gc_stop_registers test]
  · unfold gcStop4 gcStop3
    rw [gcStop2_taken test]
    rfl
  · intro p outside
    exact congrFun memory p

/-- The full two-interval frame includes every caller byte below the heap. -/
theorem gc_post_caller_byte {st out : State} {mark base initialNext depth : Nat} {r : CopyResult} {steps : Nat}
    (post : GcPost st out mark base initialNext depth r steps) {p : Address}
    (above : 31744+(st.regs .sp).toNat ≤ p.toNat) (below : p.toNat < 64512) :
    out.memory p=st.memory p := by
  apply post.outsideBytes p
  exact Or.inr (Or.inl ⟨above,by omega⟩)

/-- Two preserved caller bytes reconstruct their little-endian word without
assuming a recursive return IP. This is used for parent cdr/car saves. -/
theorem gc_post_caller_word {st out : State} {mark base initialNext depth : Nat} {r : CopyResult} {steps : Nat}
    (post : GcPost st out mark base initialNext depth r steps) (ss : st.segments .ss=0x7c0)
    {offset : Word} (above : (st.regs .sp).toNat ≤ offset.toNat)
    (below : offset.toNat+1 < 32768) :
    loadWord out .ss offset=loadWord st .ss offset := by
  let p := physical (st.segments .ss) offset
  have point : p.toNat=31744+offset.toNat := by
    change (physical (st.segments .ss) offset).toNat=_
    rw [ss,physical_boot_toNat]
  have next : (p+1).toNat=p.toNat+1 := address_next_toNat (by omega)
  change read16 out.memory (physical (out.segments .ss) offset)=read16 st.memory p
  rw [post.segments]
  change read16 out.memory p=read16 st.memory p
  unfold read16
  rw [gc_post_caller_byte post (p := p) (by omega) (by omega),gc_post_caller_byte post (p := p+1) (by omega) (by omega)]


/-- The immutable GC calling convention is distinct from the varying stack and
heap frontier. It is preserved by each full recursive return. -/
structure GcEnvironment (st : State) (mark base : Nat) : Prop where
  cs : st.segments .cs=0x7c0
  ss : st.segments .ss=0x7c0
  bx : st.regs .bx=2
  si : st.regs .si=encodeCell base
  dx : st.regs .dx=encodeCell mark

theorem GcEnvironment.afterPost {st out : State} {mark base initialNext depth : Nat} {r : CopyResult} {steps : Nat}
    (env : GcEnvironment st mark base) (post : GcPost st out mark base initialNext depth r steps) :
    GcEnvironment out mark base := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [post.segments]; exact env.cs
  · rw [post.segments]; exact env.ss
  · rw [post.registers .bx (by decide) (by decide) (by decide) (by decide)]; exact env.bx
  · rw [post.registers .si (by decide) (by decide) (by decide) (by decide)]; exact env.si
  · rw [post.registers .dx (by decide) (by decide) (by decide) (by decide)]; exact env.dx

/-- The recursive stack decrement followed by a child's RET reaches the saved
parent word. The resource hypotheses exclude sixteen-bit wrap on both actions. -/
theorem gc_child_return_sp {sp : Word} (lower : 4 ≤ sp.toNat) (upper : sp.toNat+1 < 32768) :
    (sp-BitVec.ofNat 16 4)+BitVec.ofNat 16 2=sp-BitVec.ofNat 16 2 := by
  apply BitVec.eq_of_toNat_eq
  have bound := sp.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega


private theorem word_two : (2 : Word)=BitVec.ofNat 16 2 := by decide
private theorem word_four : (4 : Word)=BitVec.ofNat 16 4 := by decide

/-- The car-call prefix writes precisely two words in [SP-4,SP). Both sides
are protected, including new symbol strings below the recursion stack floor. -/
theorem gc_enter_stack_frame {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) (entry : st.ip=304)
    (resources : GcFrameResources st) {a : Nat} {p q : Ptr}
    (source : h a=some (p,q)) (inSource : a<base) (newCell : mark≤a)
    (root : st.regs .di=encodeCell a) (dx : st.regs .dx=encodeCell mark)
    {address : Address}
    (outside : address.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (gcEnter5 st).memory address=st.memory address := by
  have lo := resources.lower
  have hi := resources.upper
  have d2 := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have d4 := word_decrement_toNat (st.regs .sp) 4 (by omega)
  have a2 : (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)).toNat=
      31744+((st.regs .sp).toNat-2) := by rw [resources.ss,physical_boot_toNat,d2]
  have a4 : (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4)).toNat=
      31744+((st.regs .sp).toNat-4) := by rw [resources.ss,physical_boot_toNat,d4]
  have memory : (gcEnter5 st).memory=write16
      (write16 st.memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)) (encodePtr q))
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4)) 315 := by
    simpa only [word_two,word_four] using gc_enter_memory_words heap entry resources source inSource newCell root dx
  rw [memory]
  rw [write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4)) (p := address)
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [a4]; omega)
    (show 31744+((st.regs .sp).toNat-4) ≤ _ by rw [a4]; omega)
    (show _+2 ≤ 31744+(st.regs .sp).toNat by rw [a4]; omega) outside]
  rw [write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)) (p := address)
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [a2]; omega)
    (show 31744+((st.regs .sp).toNat-4) ≤ _ by rw [a2]; omega)
    (show _+2 ≤ 31744+(st.regs .sp).toNat by rw [a2]; omega) outside]

/-- The post-car continuation's two stores are in [SP-2,SP+2). This interval
is exactly [parentSP-4,parentSP) when the child's RET has completed. -/
theorem gc_cdr_stack_frame {st : State} (entry : st.ip=315)
    (resources : GcCdrResources st) {p : Address}
    (outside : p.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat+2 ≤ p.toNat) :
    (gcCdr3 st).memory p=st.memory p := by
  have lo := resources.lower
  have hi := resources.upper
  have dec := word_decrement_toNat (st.regs .sp) 2 (by omega)
  have first : (physical (st.segments .ss) (st.regs .sp)).toNat=31744+(st.regs .sp).toNat := by
    rw [resources.ss,physical_boot_toNat]
  have second : (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)).toNat=
      31744+((st.regs .sp).toNat-2) := by rw [resources.ss,physical_boot_toNat,dec]
  rw [gc_cdr_memory st entry]
  rw [write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)) (p := p)
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [second]; omega)
    (show 31744+((st.regs .sp).toNat-2) ≤ _ by rw [second]; omega)
    (show _+2 ≤ 31744+(st.regs .sp).toNat+2 by rw [second]; omega) outside]
  rw [write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp)) (p := p)
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [first]; omega)
    (show 31744+((st.regs .sp).toNat-2) ≤ _ by rw [first]; omega)
    (show _+2 ≤ 31744+(st.regs .sp).toNat+2 by rw [first]; omega) outside]

/-- The finish tail only overwrites its current saved-car word and one scratch
Cons cell. The two physical intervals are derived from actual state actions. -/
theorem gc_finish_interval_frame {st : State} (entry : st.ip=320)
    (resources : GcCdrResources st) (layout : ConsLayout (gcFinish2 st)) {p : Address}
    (stackOutside : p.toNat < 31744+(st.regs .sp).toNat ∨
      31744+(st.regs .sp).toNat+2 ≤ p.toNat)
    (heapOutside : p.toNat < 31744+(st.regs .cx).toNat ∨
      31744+(st.regs .cx).toNat+4 ≤ p.toNat) :
    (gcFinish11 st).memory p=st.memory p := by
  have lo := resources.lower
  have hi := resources.upper
  have heapOutside2 : p.toNat < 31744+((gcFinish2 st).regs .cx).toNat ∨
      31744+((gcFinish2 st).regs .cx).toNat+4 ≤ p.toNat := by
    simpa [gc_finish_entry_regs] using heapOutside
  have address : (physical (st.segments .ss) (st.regs .sp)).toNat=31744+(st.regs .sp).toNat := by
    rw [resources.ss,physical_boot_toNat]
  change (cons6 (gcFinish2 st)).memory p=st.memory p
  rw [cons_interval_frame layout heapOutside2,gc_finish_call_memory st entry]
  rw [write16_interval_frame
    (address := physical (st.segments .ss) (st.regs .sp)) (p := p)
    (lower := 31744+(st.regs .sp).toNat) (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [address]; omega)
    (show 31744+(st.regs .sp).toNat ≤ _ by rw [address]; omega)
    (show _+2 ≤ 31744+(st.regs .sp).toNat+2 by rw [address]; omega) stackOutside]

/-- Control DF survives GC arithmetic, stack operations, and Cons. -/
theorem gc_cdr_direction (st : State) : (gcCdr3 st).flags.direction=st.flags.direction := rfl

theorem gc_finish_direction (st : State) : (gcFinish11 st).flags.direction=st.flags.direction := by
  change (cons6 (gcFinish2 st)).flags.direction=st.flags.direction
  rw [cons_flags]
  rfl

theorem gc_enter_direction {st : State}
    (test : ¬ (st.regs .di).toNat < (st.regs .dx).toNat) :
    (gcEnter5 st).flags.direction=st.flags.direction := by
  unfold gcEnter5 gcEnter4 gcEnter3
  rw [gcEnter2_not_taken test]
  rfl


/-- New Intern strings may extend beyond 512. Their bytes are protected by the
real recursion stack floor, rather than by the executable-code prefix alone. -/
theorem gc_post_symbol_byte {st out : State} {mark base initialNext depth symbolEnd : Nat}
    {r : CopyResult} {steps offset : Nat} (post : GcPost st out mark base initialNext depth r steps)
    (ds : st.segments .ds=0x7c0) (symbols : symbolEnd ≤ (st.regs .sp).toNat-4*depth)
    (inside : offset<symbolEnd) :
    out.memory (physical (out.segments .ds) (BitVec.ofNat 16 offset))=
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset)) := by
  rw [post.segments]
  apply post.outsideBytes
  apply Or.inl
  rw [ds,physical_boot_toNat]
  have bound := (st.regs .sp).isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- Recursive allocation preserves every original source byte, including bytes
not described by a present logical cell. Relocation is a later separate phase. -/
theorem gc_post_source_byte {st out : State} {mark base initialNext depth : Nat} {r : CopyResult}
    {steps offset : Nat} (post : GcPost st out mark base initialNext depth r steps)
    (ds : st.segments .ds=0x7c0) (capacity : initialNext<8192)
    (stackUpper : (st.regs .sp).toNat+1<32768)
    (lower : 32768≤offset) (upper : offset<32768+4*initialNext) :
    out.memory (physical (out.segments .ds) (BitVec.ofNat 16 offset))=
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset)) := by
  rw [post.segments]
  apply post.outsideBytes
  apply Or.inr
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.gc_old_runtime_post
#print axioms SectorLisp.X86.gc_post_caller_word

#print axioms SectorLisp.X86.GcEnvironment.afterPost
#print axioms SectorLisp.X86.gc_child_return_sp

#print axioms SectorLisp.X86.gc_post_caller_byte

#print axioms SectorLisp.X86.gc_enter_stack_frame
#print axioms SectorLisp.X86.gc_cdr_stack_frame
#print axioms SectorLisp.X86.gc_finish_interval_frame
#print axioms SectorLisp.X86.gc_cdr_direction
#print axioms SectorLisp.X86.gc_finish_direction
#print axioms SectorLisp.X86.gc_enter_direction

#print axioms SectorLisp.X86.gc_post_symbol_byte
#print axioms SectorLisp.X86.gc_post_source_byte
