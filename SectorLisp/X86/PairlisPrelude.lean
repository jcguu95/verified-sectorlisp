import SectorLisp.X86.PairlisMachine
import SectorLisp.X86.RuntimeGc

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem pairlis_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (frontier : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,frontier.trans rep.frontier,
    rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

/-- Stack/heap separation protects every allocated word, including sharing.
No heap frame is assumed as an input postcondition. -/
theorem pairlis_heap_stack_store {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) {offset : Word}
    (layout : StackWordLayout st offset) (value : Word) :
    MachineHeap (storeWord st .ss offset value) heap next := by
  refine ⟨rep.ds,rep.capacity,rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  have bound : address < 8192 := by
    have := rep.domain address car cdr cell
    have := rep.capacity
    omega
  have first : loadWord (storeWord st .ss offset value) .ds (encodeCell address) =
      loadWord st .ds (encodeCell address) := by
    simpa using stack_store_heap_field layout rep.ds bound 0 (by decide) value
  have second : loadWord (storeWord st .ss offset value) .ds (encodeCell address+2) =
      loadWord st .ds (encodeCell address+2) := by
    simpa using stack_store_heap_field layout rep.ds bound 2 (by decide) value
  simpa only [MachineCell,first,second] using rep.encoded address car cdr cell

theorem pairlis_push_heap {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (layout : StackWordLayout st (st.regs .sp-2))
    (source : Operand) (length : Nat) :
    MachineHeap (execute (.push source) length st) heap next := by
  let before := setReg (setIp st (st.ip+BitVec.ofNat 16 length)) .sp (st.regs .sp-2)
  have prepared : MachineHeap before heap next :=
    pairlis_heap_frame rep rfl rfl (by simp [before,setReg,setIp])
  have space : StackWordLayout before (st.regs .sp-2) :=
    ⟨layout.cs,layout.ss,layout.lower,layout.upper⟩
  exact pairlis_heap_stack_store prepared space _

theorem pairlis_call_heap {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (layout : StackWordLayout st (st.regs .sp-2))
    (displacement : Word) (length : Nat) :
    MachineHeap (execute (.callRelative displacement) length st) heap next := by
  let before := setReg (setIp st (st.ip+BitVec.ofNat 16 length)) .sp (st.regs .sp-2)
  have prepared : MachineHeap before heap next :=
    pairlis_heap_frame rep rfl rfl (by simp [before,setReg,setIp])
  have space : StackWordLayout before (st.regs .sp-2) :=
    ⟨layout.cs,layout.ss,layout.lower,layout.upper⟩
  have stored := pairlis_heap_stack_store prepared space (st.ip+BitVec.ofNat 16 length)
  exact pairlis_heap_frame stored rfl rfl rfl

/-- The five real actions at 348,349,351,353,355. PUSH stores the parameter
tail; the subsequent CALL stores the real next IP in a separate word. -/
def pairlisPrep1 (st : State) := pairlisArgument st
def pairlisPrep2 (st : State) :=
  execute (.push (.memory ⟨some .bx,some .di,0,.ds⟩)) 2 (pairlisPrep1 st)
def pairlisPrep3 (st : State) :=
  execute (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩)) 2 (pairlisPrep2 st)
def pairlisPrep4 (st : State) :=
  execute (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩)) 2 (pairlisPrep3 st)
def pairlisPrep5 (st : State) :=
  execute (.callRelative (BitVec.ofNat 16 65418)) 3 (pairlisPrep4 st)

macro "pairlis_prep_simp" : tactic => `(tactic| simp [pairlisPrep1,pairlisPrep2,pairlisPrep3,
  pairlisPrep4,pairlisPrep5,pairlisArgument,pairlisSiteInstruction,RuntimeCore.execute,
  LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,lodswData,readOperand,
  writeOperand,effectiveOffset,setIp,setReg,storeWord,setMemory])

/-- The saved-tail PUSH and CALL consume exactly four stack bytes modulo the
word width; the explicit layouts used by the trace rule exclude actual wrap. -/
theorem pairlis_prep_register_frame (st : State) :
    (pairlisPrep4 st).regs .sp = st.regs .sp-2 ∧
    (pairlisPrep5 st).regs .sp = st.regs .sp-2-2 ∧
    (pairlisPrep5 st).regs .cx = st.regs .cx ∧
    (pairlisPrep5 st).regs .dx = st.regs .dx ∧
    (pairlisPrep5 st).regs .bx = st.regs .bx ∧
    (pairlisPrep5 st).regs .bp = st.regs .bp ∧
    (pairlisPrep5 st).segments = st.segments ∧
    (pairlisPrep5 st).flags = st.flags := by
  pairlis_prep_simp

private theorem pairlis_prep_ips {st : State} (entry : st.ip = 348) :
    (pairlisPrep1 st).ip = 349 ∧ (pairlisPrep2 st).ip = 351 ∧
    (pairlisPrep3 st).ip = 353 ∧ (pairlisPrep4 st).ip = 355 ∧
    (pairlisPrep5 st).ip = 240 := by
  pairlis_prep_simp
  rw [entry]
  decide

/-- Every instruction is fetched from its consumed fixed bytes. Stack/code
separation derives the code loading after both stores. Heap preservation comes
from the real two-byte stores and the bounded four-byte heap representation. -/
theorem pairlis_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 5 st (pairlisPrep5 st) ∧
    MachineHeap (pairlisPrep5 st) heap next ∧ RuntimeCodeLoaded (pairlisPrep5 st) ∧
    (pairlisPrep5 st).ip = 240 := by
  have ips := pairlis_prep_ips entry
  have firstHeap : MachineHeap (pairlisPrep1 st) heap next :=
    pairlis_heap_frame rep rfl rfl rfl
  have firstCode : RuntimeCodeLoaded (pairlisPrep1 st) := loaded
  have firstSp : (pairlisPrep1 st).regs .sp = st.regs .sp := by pairlis_prep_simp
  have pushLayout : StackWordLayout (pairlisPrep1 st) ((pairlisPrep1 st).regs .sp-2) :=
    stack_decrement_layout (st := pairlisPrep1 st) cs ss 2
      (by rw [firstSp]; omega) (by rw [firstSp]; exact upper)
  have secondHeap := pairlis_push_heap firstHeap pushLayout
    (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have secondCode := push_runtime_loaded firstCode pushLayout
    (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have thirdHeap : MachineHeap (pairlisPrep3 st) heap next :=
    pairlis_heap_frame secondHeap rfl rfl rfl
  have thirdCode : RuntimeCodeLoaded (pairlisPrep3 st) := secondCode
  have fourthHeap : MachineHeap (pairlisPrep4 st) heap next :=
    pairlis_heap_frame thirdHeap rfl rfl rfl
  have fourthCode : RuntimeCodeLoaded (pairlisPrep4 st) := thirdCode
  have sp := (pairlis_prep_register_frame st).1
  have decremented : ((pairlisPrep4 st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [sp]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have callLayout : StackWordLayout (pairlisPrep4 st) ((pairlisPrep4 st).regs .sp-2) :=
    stack_decrement_layout (st := pairlisPrep4 st) cs ss 2
      (by rw [decremented]; omega) (by rw [decremented]; omega)
  have fifthHeap := pairlis_call_heap fourthHeap callLayout (BitVec.ofNat 16 65418) 3
  have fifthCode := call_runtime_loaded fourthCode callLayout (BitVec.ofNat 16 65418) 3
  have firstStep : FullCore.step st = some (pairlisPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .lodsw) (length := 1) loaded 348 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (pairlisPrep1 st) = some (pairlisPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))
      (length := 2) firstCode 349 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have thirdStep : FullCore.step (pairlisPrep2 st) = some (pairlisPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) secondCode 351 2 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourthStep : FullCore.step (pairlisPrep3 st) = some (pairlisPrep4 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩)))
      (length := 2) thirdCode 353 2 ips.2.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fifthStep : FullCore.step (pairlisPrep4 st) = some (pairlisPrep5 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65418)))
      (length := 3) fourthCode 355 3 ips.2.2.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  exact ⟨.succ firstStep (.succ secondStep (.succ thirdStep
    (.succ fourthStep (.succ fifthStep (.zero _))))),fifthHeap,fifthCode,ips.2.2.2.2⟩

/-- The architectural extension retains the same actual prefix, for every
allowed instruction choice. There is no TEST within this five-step suffix. -/
theorem pairlis_prep_architecture {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 348) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    ArchitectureCore.Steps 5 st (pairlisPrep5 st) ∧
    (∀ out, ArchitectureCore.Steps 5 st out → out = pairlisPrep5 st) := by
  have execution := (pairlis_prep_execution rep loaded entry cs ss lower upper).1
  exact ⟨ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift execution)),
    fun out actual => ArchitectureCore.full_trace_exact execution actual⟩

/-- CALL saves the actual next instruction address 358, which RET in Cons
will read. It does not assume the intended continuation as a machine post. -/
theorem pairlis_first_cons_return {st : State} (entry : st.ip = 348) :
    loadWord (pairlisPrep5 st) .ss ((pairlisPrep5 st).regs .sp) = 358 := by
  have ip := (pairlis_prep_ips entry).2.2.2.1
  change read16 (write16 (pairlisPrep4 st).memory
    (physical ((pairlisPrep4 st).segments .ss) ((pairlisPrep4 st).regs .sp-2))
    ((pairlisPrep4 st).ip+3))
    (physical ((pairlisPrep4 st).segments .ss) ((pairlisPrep4 st).regs .sp-2)) = 358
  rw [write16_at,ip]
  rfl


private theorem pairlis_pointer_words {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) {pointer car cdr : Ptr}
    (cell : Lisp.fetch heap pointer = some (car,cdr)) :
    MachineCell st (encodePtr pointer) (encodePtr car) (encodePtr cdr) := by
  cases pointer with
  | atom symbol => cases cell
  | cell address => exact rep.encoded address car cdr cell

/-- The first Cons receives actual heap words for the parameter and argument,
while SI already denotes the remaining argument list. The intervening saved-
tail stack write cannot corrupt either source cell, as derived from the layout. -/
theorem pairlis_first_cons_arguments {st : State} {heap : Heap} {next : Nat}
    {parameters arguments p ps q qs : Ptr} (rep : MachineHeap st heap next)
    (parameterCell : Lisp.fetch heap parameters = some (p,ps))
    (argumentCell : Lisp.fetch heap arguments = some (q,qs))
    (parametersWord : st.regs .di = encodePtr parameters)
    (argumentsWord : st.regs .si = encodePtr arguments)
    (forward : st.flags.direction = false)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    (pairlisPrep5 st).regs .ax = encodePtr q ∧
    (pairlisPrep5 st).regs .di = encodePtr p ∧
    (pairlisPrep5 st).regs .si = encodePtr qs := by
  have argument := pairlis_argument_words rep argumentCell argumentsWord forward
  have firstHeap : MachineHeap (pairlisPrep1 st) heap next :=
    pairlis_heap_frame rep rfl rfl rfl
  have firstSp : (pairlisPrep1 st).regs .sp = st.regs .sp := by pairlis_prep_simp
  have pushLayout : StackWordLayout (pairlisPrep1 st) ((pairlisPrep1 st).regs .sp-2) :=
    stack_decrement_layout (st := pairlisPrep1 st) cs ss 2
      (by rw [firstSp]; omega) (by rw [firstSp]; exact upper)
  have secondHeap : MachineHeap (pairlisPrep2 st) heap next :=
    pairlis_push_heap firstHeap pushLayout (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have parameterWords := pairlis_pointer_words secondHeap parameterCell
  have argumentWords := pairlis_pointer_words secondHeap argumentCell
  refine ⟨?_,?_,?_⟩
  · change (pairlisArgument st).regs .ax = encodePtr q
    exact argument.1
  · have endpoint : (pairlisPrep5 st).regs .di =
        loadWord (pairlisPrep2 st) .ds (st.regs .di) := by pairlis_prep_simp
    rw [endpoint,parametersWord]
    exact parameterWords.1
  · have endpoint : (pairlisPrep5 st).regs .si =
        loadWord (pairlisPrep2 st) .ds ((pairlisArgument st).regs .si) := by
      pairlis_prep_simp <;> rfl
    rw [endpoint,argument.2.1]
    exact argumentWords.2

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_heap_stack_store
#print axioms SectorLisp.X86.pairlis_push_heap
#print axioms SectorLisp.X86.pairlis_call_heap
#print axioms SectorLisp.X86.pairlis_prep_register_frame
#print axioms SectorLisp.X86.pairlis_prep_execution
#print axioms SectorLisp.X86.pairlis_prep_architecture
#print axioms SectorLisp.X86.pairlis_first_cons_return

#print axioms SectorLisp.X86.pairlis_first_cons_arguments
