import SectorLisp.X86.GcStaging

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A two-byte stack store lies above the image and below the assembly heap.
These are concrete offset bounds; no code/heap frame is assumed. -/
structure StackWordLayout (st : State) (offset : Word) : Prop where
  cs : st.segments .cs = 0x7c0
  ss : st.segments .ss = 0x7c0
  lower : 512 ≤ offset.toNat
  upper : offset.toNat + 1 < 32768

theorem address_next_toNat {a : Address} (bound : a.toNat + 1 < 1048576) :
    (a + 1).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem wordApart_symm {a b : Address} (apart : WordApart a b) : WordApart b a :=
  ⟨apart.1.symm, apart.2.2.1.symm, apart.2.1.symm, apart.2.2.2.symm⟩

theorem stack_word_bounds {st : State} {offset : Word} (layout : StackWordLayout st offset) :
    offset.toNat + 1 < 65536 ∧
    (physical (st.segments .ss) offset).toNat + 1 < 1048576 := by
  have := layout.upper
  refine ⟨by omega, ?_⟩
  rw [layout.ss, physical_boot_toNat]
  omega

theorem stack_code_apart {st : State} {offset : Word} (layout : StackWordLayout st offset)
    (i : Nat) (hi : i < 512) :
    physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments .ss) offset ∧
    physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments .ss) offset + 1 := by
  have code : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat = 31744 + i := by
    rw [layout.cs, physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have stack : (physical (st.segments .ss) offset).toNat = 31744 + offset.toNat := by
    rw [layout.ss, physical_boot_toNat]
  have next := address_next_toNat (stack_word_bounds layout).2
  have lower := layout.lower
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [code, stack] at this
    omega
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [code, next, stack] at this
    omega

theorem codeLoaded_stack_store {st : State} {offset : Word} (loaded : CodeLoaded st)
    (layout : StackWordLayout st offset) (value : Word) :
    CodeLoaded (storeWord st .ss offset value) :=
  codeLoaded_storeWord loaded .ss offset value (stack_code_apart layout)

/-- Every allocated four-byte heap field lies above the complete stack word. -/
theorem stack_heap_apart {st : State} {offset : Word} (layout : StackWordLayout st offset)
    (ds : st.segments .ds = 0x7c0) {a : Nat} (bound : a < 8192)
    (d : Nat) (field : d ≤ 2) :
    WordApart (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d))
      (physical (st.segments .ss) offset) := by
  have heap : (physical (st.segments .ds) (encodeCell a + BitVec.ofNat 16 d)).toNat =
      64512 + 4 * a + d := by
    rw [ds, cellField_toNat bound d field]
  have stack : (physical (st.segments .ss) offset).toNat = 31744 + offset.toNat := by
    rw [layout.ss, physical_boot_toNat]
  have upper := layout.upper
  apply wordApart_symm
  apply wordApart_of_lt (stack_word_bounds layout).2
  · rw [heap]; omega
  · rw [heap, stack]; omega

theorem stack_store_heap_field {st : State} {offset : Word}
    (layout : StackWordLayout st offset) (ds : st.segments .ds = 0x7c0)
    {a : Nat} (bound : a < 8192) (d : Nat) (field : d ≤ 2) (value : Word) :
    loadWord (storeWord st .ss offset value) .ds (encodeCell a + BitVec.ofNat 16 d) =
      loadWord st .ds (encodeCell a + BitVec.ofNat 16 d) := by
  have apart := stack_heap_apart layout ds bound d field
  exact read16_frame apart.1 apart.2.1 apart.2.2.1 apart.2.2.2

/-- PUSH and CALL stack writes preserve both original and preadjusted scratch
fields. The frame follows from stack/heap separation, despite changed memory. -/
theorem stagedHeap_stack_store {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next) {offset : Word}
    (layout : StackWordLayout st offset) (value : Word) :
    StagedHeap (storeWord st .ss offset value) h mark base next := by
  refine ⟨heap.order, heap.lower, heap.ds, heap.capacity, heap.frontier,
    heap.domain, heap.children, heap.sourceChildren, heap.scratchChildren, ?_⟩
  intro a p q hc
  have bound : a < 8192 := by have := heap.domain a p q hc; have := heap.capacity; omega
  have car : loadWord (storeWord st .ss offset value) .ds (encodeCell a) =
      loadWord st .ds (encodeCell a) := by
    simpa using stack_store_heap_field layout heap.ds bound 0 (by decide) value
  have cdr : loadWord (storeWord st .ss offset value) .ds (encodeCell a + 2) =
      loadWord st .ds (encodeCell a + 2) := by
    simpa using stack_store_heap_field layout heap.ds bound 2 (by decide) value
  simpa only [MachineCell, car, cdr] using heap.encoded a p q hc

/-- A real stack store changes only its two bytes, so caller bytes above it can
be protected independently of their values or logical Lisp interpretation. -/
theorem stack_store_byte_frame {st : State} {offset value : Word} {p : Address}
    (first : p ≠ physical (st.segments .ss) offset)
    (second : p ≠ physical (st.segments .ss) offset + 1) :
    (storeWord st .ss offset value).memory p = st.memory p :=
  write16_frame first second

theorem stack_store_upper_byte {st : State} {offset value : Word}
    (layout : StackWordLayout st offset) {p : Address}
    (above : (physical (st.segments .ss) offset).toNat + 1 < p.toNat) :
    (storeWord st .ss offset value).memory p = st.memory p := by
  apply stack_store_byte_frame
  · intro eq
    have := congrArg BitVec.toNat eq
    omega
  · intro eq
    have := congrArg BitVec.toNat eq
    rw [address_next_toNat (stack_word_bounds layout).2] at this
    omega

theorem stack_store_here {st : State} {offset : Word} (value : Word) :
    loadWord (storeWord st .ss offset value) .ss offset = value :=
  write16_at st.memory (physical (st.segments .ss) offset) value

/-- The resource condition rules out sixteen-bit subtraction wrap. -/
theorem word_decrement_toNat (sp : Word) (d : Nat) (lower : d ≤ sp.toNat) :
    (sp - BitVec.ofNat 16 d).toNat = sp.toNat - d := by
  have bound : sp.toNat < 65536 := sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stack_decrement_layout {st : State} (cs : st.segments .cs = 0x7c0)
    (ss : st.segments .ss = 0x7c0) (d : Nat)
    (lower : 512 + d ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat + 1 < 32768) :
    StackWordLayout st (st.regs .sp - BitVec.ofNat 16 d) := by
  have exactOffset := word_decrement_toNat (st.regs .sp) d (by omega)
  exact ⟨cs, ss, by rw [exactOffset]; omega, by rw [exactOffset]; omega⟩

/-- Generic PUSH uses the original operand value (with the architectural SP
special case), while its actual stack write preserves the staged heap. -/
theorem push_stagedHeap {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next)
    (layout : StackWordLayout st (st.regs .sp - 2))
    (source : Operand) (length : Nat) :
    StagedHeap (execute (.push source) length st) h mark base next := by
  let before := setReg (setIp st (st.ip + BitVec.ofNat 16 length)) .sp (st.regs .sp - 2)
  have staged : StagedHeap before h mark base next :=
    stagedHeap_frame heap rfl rfl (by simp [before, setReg, setIp])
  have space : StackWordLayout before (st.regs .sp - 2) :=
    ⟨layout.cs, layout.ss, layout.lower, layout.upper⟩
  exact stagedHeap_stack_store staged space _

theorem push_loaded {st : State} (loaded : CodeLoaded st)
    (layout : StackWordLayout st (st.regs .sp - 2))
    (source : Operand) (length : Nat) :
    CodeLoaded (execute (.push source) length st) := by
  let before := setReg (setIp st (st.ip + BitVec.ofNat 16 length)) .sp (st.regs .sp - 2)
  have code : CodeLoaded before := codeLoaded_setReg (codeLoaded_setIp loaded _) _ _
  have space : StackWordLayout before (st.regs .sp - 2) :=
    ⟨layout.cs, layout.ss, layout.lower, layout.upper⟩
  exact codeLoaded_stack_store code space _

/-- CALL's saved next IP is an actual stack word store; its branch does not
change the heap representation or loaded code. -/
theorem call_stagedHeap {st : State} {h : Heap} {mark base next : Nat}
    (heap : StagedHeap st h mark base next)
    (layout : StackWordLayout st (st.regs .sp - 2))
    (displacement : Word) (length : Nat) :
    StagedHeap (execute (.callRelative displacement) length st) h mark base next := by
  let before := setReg (setIp st (st.ip + BitVec.ofNat 16 length)) .sp (st.regs .sp - 2)
  have staged : StagedHeap before h mark base next :=
    stagedHeap_frame heap rfl rfl (by simp [before, setReg, setIp])
  have space : StackWordLayout before (st.regs .sp - 2) :=
    ⟨layout.cs, layout.ss, layout.lower, layout.upper⟩
  have saved := stagedHeap_stack_store staged space (st.ip + BitVec.ofNat 16 length)
  exact stagedHeap_frame saved rfl rfl rfl

theorem call_loaded {st : State} (loaded : CodeLoaded st)
    (layout : StackWordLayout st (st.regs .sp - 2))
    (displacement : Word) (length : Nat) :
    CodeLoaded (execute (.callRelative displacement) length st) := by
  let before := setReg (setIp st (st.ip + BitVec.ofNat 16 length)) .sp (st.regs .sp - 2)
  have code : CodeLoaded before := codeLoaded_setReg (codeLoaded_setIp loaded _) _ _
  have space : StackWordLayout before (st.regs .sp - 2) :=
    ⟨layout.cs, layout.ss, layout.lower, layout.upper⟩
  have saved := codeLoaded_stack_store code space (st.ip + BitVec.ofNat 16 length)
  exact codeLoaded_setIp saved _

end SectorLisp.X86

#print axioms SectorLisp.X86.address_next_toNat
#print axioms SectorLisp.X86.wordApart_symm
#print axioms SectorLisp.X86.stack_word_bounds
#print axioms SectorLisp.X86.stack_code_apart
#print axioms SectorLisp.X86.codeLoaded_stack_store
#print axioms SectorLisp.X86.stack_heap_apart
#print axioms SectorLisp.X86.stack_store_heap_field
#print axioms SectorLisp.X86.stagedHeap_stack_store
#print axioms SectorLisp.X86.stack_store_byte_frame
#print axioms SectorLisp.X86.stack_store_upper_byte
#print axioms SectorLisp.X86.stack_store_here
#print axioms SectorLisp.X86.word_decrement_toNat
#print axioms SectorLisp.X86.stack_decrement_layout

#print axioms SectorLisp.X86.push_stagedHeap
#print axioms SectorLisp.X86.push_loaded
#print axioms SectorLisp.X86.call_stagedHeap
#print axioms SectorLisp.X86.call_loaded
