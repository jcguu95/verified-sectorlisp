import SectorLisp.X86.PairlisFirstCons

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem pairlis_second_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

/-- Exchange the newly allocated binding into DI, move the old environment
into AX, and save the actual second Cons return IP in the stack word. -/
def pairlisSecond1 (st : State) := execute (.xchgReg .ax .di) 1 st
def pairlisSecond2 (st : State) := execute (.xchgReg .ax .dx) 1 (pairlisSecond1 st)
def pairlisSecond3 (st : State) :=
  execute (.callRelative (BitVec.ofNat 16 65413)) 3 (pairlisSecond2 st)

macro "pairlis_second_simp" : tactic => `(tactic| simp [pairlisSecond1,pairlisSecond2,
  pairlisSecond3,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp,storeWord,setMemory])

theorem pairlis_second_registers (st : State) :
    (pairlisSecond3 st).regs .di = st.regs .ax ∧
    (pairlisSecond3 st).regs .ax = st.regs .dx ∧
    (pairlisSecond3 st).regs .dx = st.regs .di ∧
    (pairlisSecond3 st).regs .si = st.regs .si ∧
    (pairlisSecond3 st).regs .cx = st.regs .cx ∧
    (pairlisSecond3 st).regs .sp = st.regs .sp-2 ∧
    (pairlisSecond3 st).regs .bp = st.regs .bp ∧
    (pairlisSecond3 st).regs .bx = st.regs .bx ∧
    (pairlisSecond3 st).segments = st.segments ∧
    (pairlisSecond3 st).flags = st.flags := by
  pairlis_second_simp

theorem pairlis_second_memory {st : State} (entry : st.ip = 358) :
    (pairlisSecond3 st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) 363 := by
  pairlis_second_simp
  rw [entry]
  rfl

/-- The source heap and bounded stack derive code and heap preservation by
the CALL store. The exact three fixed prefixes execute all admitted choices. -/
theorem pairlis_second_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 358) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 3 st (pairlisSecond3 st) ∧
    ArchitectureCore.Steps 3 st (pairlisSecond3 st) ∧
    MachineHeap (pairlisSecond3 st) heap next ∧ RuntimeCodeLoaded (pairlisSecond3 st) ∧
    (pairlisSecond3 st).ip = 240 ∧
    (∀ out, ArchitectureCore.Steps 3 st out → out = pairlisSecond3 st) := by
  have firstHeap : MachineHeap (pairlisSecond1 st) heap next :=
    ⟨rep.ds,rep.capacity,rep.frontier,rep.domain,rep.children,rep.encoded⟩
  have secondHeap : MachineHeap (pairlisSecond2 st) heap next :=
    ⟨firstHeap.ds,firstHeap.capacity,firstHeap.frontier,firstHeap.domain,
      firstHeap.children,firstHeap.encoded⟩
  have firstCode : RuntimeCodeLoaded (pairlisSecond1 st) := loaded
  have secondCode : RuntimeCodeLoaded (pairlisSecond2 st) := firstCode
  have secondSp : (pairlisSecond2 st).regs .sp = st.regs .sp := by pairlis_second_simp
  have layout : StackWordLayout (pairlisSecond2 st) ((pairlisSecond2 st).regs .sp-2) :=
    stack_decrement_layout (st := pairlisSecond2 st) cs ss 2
      (by rw [secondSp]; exact lower) (by rw [secondSp]; exact upper)
  have thirdHeap := pairlis_call_heap secondHeap layout (BitVec.ofNat 16 65413) 3
  have thirdCode := call_runtime_loaded secondCode layout (BitVec.ofNat 16 65413) 3
  have firstIp : (pairlisSecond1 st).ip = 359 := by
    pairlis_second_simp
    rw [entry]
    rfl
  have secondIp : (pairlisSecond2 st).ip = 360 := by
    pairlis_second_simp
    rw [entry]
    rfl
  have thirdIp : (pairlisSecond3 st).ip = 240 := by
    pairlis_second_simp
    rw [entry]
    rfl
  have firstStep : FullCore.step st = some (pairlisSecond1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .di)) (length := 1) loaded 358 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (pairlisSecond1 st) = some (pairlisSecond2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .dx)) (length := 1) firstCode 359 1 firstIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have thirdStep : FullCore.step (pairlisSecond2 st) = some (pairlisSecond3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65413))) (length := 3) secondCode 360 3 secondIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 3 st (pairlisSecond3 st) :=
    .succ firstStep (.succ secondStep (.succ thirdStep (.zero _)))
  exact ⟨full,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)),thirdHeap,thirdCode,thirdIp,
    fun out actual => ArchitectureCore.full_trace_exact full actual⟩

/-- The real CALL's only two changed bytes are below the saved parameter tail.
Both lower symbol bytes and upper saved caller bytes can use this frame. -/
theorem pairlis_second_byte_frame {st : State} (entry : st.ip = 358)
    (ss : st.segments .ss = 0x7c0) (lower : 514 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) {p : Address}
    (outside : p.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ p.toNat) :
    (pairlisSecond3 st).memory p = st.memory p := by
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat =
      31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,pairlis_second_word_two,word_decrement_toNat (st.regs .sp) 2 (by omega)]
  rw [pairlis_second_memory entry]
  exact write16_interval_frame (lower := 31744+((st.regs .sp).toNat-2))
    (upper := 31744+(st.regs .sp).toNat)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

/-- Reconstruct the state-indexed representation after the actual two-byte
stack store; all atomic field byte reads lie below the stated stack floor. -/
theorem pairlis_second_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 358) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) :
    EvalMemoryRep semantic (pairlisSecond3 st) := by
  have run := pairlis_second_execution rep.heap loaded entry cs ss lower upper
  have frame := pairlis_second_registers st
  refine ⟨run.2.2.1,?_,frame.2.2.2.2.2.2.1.trans rep.cache⟩
  apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun frame.2.2.2.2.2.2.2.2.1 .ds)
  · intro symbol car cdr defined distance bound
    have extent := (rep.atomic symbol car cdr defined).1
    have below := atomicBelow symbol car cdr defined
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat =
        31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply pairlis_second_byte_frame entry ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr defined
    exact (rep.atomic symbol car cdr defined).2.1

theorem pairlis_second_cons_return {st : State} (entry : st.ip = 358) :
    loadWord (pairlisSecond3 st) .ss ((pairlisSecond3 st).regs .sp) = 363 := by
  change read16 (pairlisSecond3 st).memory
    (physical (st.segments .ss) (st.regs .sp-2)) = 363
  rw [pairlis_second_memory entry,write16_at]

/-- Every original caller word at or above SP survives the CALL, including
SP's saved parameter tail. No expected value of that word is required. -/
theorem pairlis_second_caller_word {st : State} (entry : st.ip = 358)
    (ss : st.segments .ss = 0x7c0) (lower : 514 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) {offset : Word}
    (above : (st.regs .sp).toNat ≤ offset.toNat) (bounded : offset.toNat+1 < 32768) :
    loadWord (pairlisSecond3 st) .ss offset = loadWord st .ss offset := by
  have point : (physical (st.segments .ss) offset).toNat = 31744+offset.toNat := by
    rw [ss,physical_boot_toNat]
  have next : (physical (st.segments .ss) offset+1).toNat = 31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point]; omega),point]
  have first := pairlis_second_byte_frame entry ss lower upper
    (p := physical (st.segments .ss) offset) (Or.inr (by rw [point]; omega))
  have second := pairlis_second_byte_frame entry ss lower upper
    (p := physical (st.segments .ss) offset+1) (Or.inr (by rw [next]; omega))
  change read16 (pairlisSecond3 st).memory (physical (st.segments .ss) offset) =
    read16 st.memory (physical (st.segments .ss) offset)
  unfold read16
  rw [first,second]

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_second_registers
#print axioms SectorLisp.X86.pairlis_second_memory
#print axioms SectorLisp.X86.pairlis_second_execution
#print axioms SectorLisp.X86.pairlis_second_byte_frame
#print axioms SectorLisp.X86.pairlis_second_eval_memory
#print axioms SectorLisp.X86.pairlis_second_cons_return
#print axioms SectorLisp.X86.pairlis_second_caller_word
