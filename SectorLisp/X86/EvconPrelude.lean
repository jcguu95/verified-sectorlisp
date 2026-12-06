import SectorLisp.X86.EvalCondDispatch
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Actual predicate-call setup: save clauses, fetch the clause/test, then
CALL Eval. Both stack words are architectural stores, not expected outcomes. -/
def evconPrep1 (st : State) := execute (.push (.reg .di)) 1 st
def evconPrep2 (st : State) := execute (.mov (.reg .si) (.memory ⟨some .di,none,0,.ds⟩)) 2 (evconPrep1 st)
def evconPrep3 (st : State) := FullCore.execute .lodsw 1 (evconPrep2 st)
def evconPrep4 (st : State) := execute (.callRelative (BitVec.ofNat 16 12)) 3 (evconPrep3 st)

macro "evcon_prep_simp" : tactic => `(tactic| simp [evconPrep1,evconPrep2,evconPrep3,evconPrep4,
  FullCore.execute,SectorLisp.X86.execute,lodswData,readOperand,writeOperand,effectiveOffset,
  setReg,setIp,storeWord,setMemory])

theorem evcon_prep_frame (st : State) :
    (evconPrep4 st).regs .sp = st.regs .sp-2-2 ∧
    (evconPrep4 st).regs .di = st.regs .di ∧
    (evconPrep4 st).regs .dx = st.regs .dx ∧
    (evconPrep4 st).regs .cx = st.regs .cx ∧
    (evconPrep4 st).regs .bx = st.regs .bx ∧
    (evconPrep4 st).regs .bp = st.regs .bp ∧
    (evconPrep4 st).segments = st.segments ∧ (evconPrep4 st).flags = st.flags := by
  evcon_prep_simp

private theorem evcon_heap_read_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (cx : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,cx.trans rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

private theorem evcon_prep_ips {st : State} (entry : st.ip = 390) :
    (evconPrep1 st).ip = 391 ∧ (evconPrep2 st).ip = 393 ∧
    (evconPrep3 st).ip = 394 ∧ (evconPrep4 st).ip = 409 := by
  evcon_prep_simp
  rw [entry]
  decide

/-- All setup bytes are decoded from the fixed image. Source stack/code/heap
separation derives safety and representation after each store; the callee Eval
result is not part of this setup theorem. -/
theorem evcon_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 390)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 4 st (evconPrep4 st) ∧ ArchitectureCore.Steps 4 st (evconPrep4 st) ∧
    MachineHeap (evconPrep4 st) heap next ∧ RuntimeCodeLoaded (evconPrep4 st) ∧
    (evconPrep4 st).ip = 409 ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = evconPrep4 st) := by
  have pushLayout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have firstHeap := pairlis_push_heap rep pushLayout (.reg .di) 1
  have firstCode := push_runtime_loaded loaded pushLayout (.reg .di) 1
  have secondHeap : MachineHeap (evconPrep2 st) heap next := evcon_heap_read_frame firstHeap rfl rfl rfl
  have secondCode : RuntimeCodeLoaded (evconPrep2 st) := firstCode
  have thirdHeap : MachineHeap (evconPrep3 st) heap next := evcon_heap_read_frame secondHeap rfl rfl rfl
  have thirdCode : RuntimeCodeLoaded (evconPrep3 st) := secondCode
  have thirdStack : (evconPrep3 st).regs .sp = st.regs .sp-2 := by evcon_prep_simp
  have stackNat : ((evconPrep3 st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [thirdStack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have callLayout : StackWordLayout (evconPrep3 st) ((evconPrep3 st).regs .sp-2) :=
    stack_decrement_layout (st := evconPrep3 st) cs ss 2 (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  have finalHeap := pairlis_call_heap thirdHeap callLayout (BitVec.ofNat 16 12) 3
  have finalCode := call_runtime_loaded thirdCode callLayout (BitVec.ofNat 16 12) 3
  have ips := evcon_prep_ips entry
  have first : FullCore.step st = some (evconPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .di))) (length := 1) loaded 390 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evconPrep1 st) = some (evconPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .si) (.memory ⟨some .di,none,0,.ds⟩))) (length := 2) firstCode 391 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evconPrep2 st) = some (evconPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .lodsw) (length := 1) secondCode 393 1 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourth : FullCore.step (evconPrep3 st) = some (evconPrep4 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 12))) (length := 3) thirdCode 394 3 ips.2.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 4 st (evconPrep4 st) := .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  exact ⟨trace,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    finalHeap,finalCode,ips.2.2.2,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- The two exact stores are the saved original DI and actual return IP397. -/
theorem evcon_prep_memory {st : State} (entry : st.ip = 390) :
    (evconPrep4 st).memory = write16 (write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (st.regs .di))
      (physical (st.segments .ss) (st.regs .sp-2-2)) 397 := by
  evcon_prep_simp
  rw [entry]
  rfl

theorem evcon_prep_byte_frame {st : State} (entry : st.ip = 390) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) : (evconPrep4 st).memory address = st.memory address := by
  have firstOffset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have secondOffset : (st.regs .sp-2-2).toNat = (st.regs .sp-2).toNat-2 :=
    word_decrement_toNat (st.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,firstOffset]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,secondOffset,firstOffset]
    omega
  rw [evcon_prep_memory entry]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- The actual CALL pushes its next IP, which recursive Eval's RET must read. -/
theorem evcon_prep_return {st : State} (entry : st.ip = 390) :
    loadWord (evconPrep4 st) .ss ((evconPrep4 st).regs .sp) = 397 := by
  have callIp := (evcon_prep_ips entry).2.2.1
  change read16 (write16 (evconPrep3 st).memory
    (physical ((evconPrep3 st).segments .ss) ((evconPrep3 st).regs .sp-2))
    ((evconPrep3 st).ip+3))
    (physical ((evconPrep3 st).segments .ss) ((evconPrep3 st).regs .sp-2)) = 397
  rw [write16_at,callIp]
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_prep_frame
#print axioms SectorLisp.X86.evcon_prep_execution
#print axioms SectorLisp.X86.evcon_prep_memory
#print axioms SectorLisp.X86.evcon_prep_byte_frame
#print axioms SectorLisp.X86.evcon_prep_return
