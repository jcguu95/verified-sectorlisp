import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem evlis_prep_word_two : (2 : Word) = BitVec.ofNat 16 2 := by decide

/-- Actual Evlis nonempty setup after TEST/JZ: save the original tail,
read the head after that PUSH, then CALL Eval. No callee result is assumed. -/
def evlisPrep1 (st : State) := execute (.push (.memory ⟨some .bx,some .di,0,.ds⟩)) 2 st
def evlisPrep2 (st : State) := execute (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩)) 2 (evlisPrep1 st)
def evlisPrep3 (st : State) := execute (.callRelative (BitVec.ofNat 16 175)) 3 (evlisPrep2 st)

macro "evlis_prep_simp" : tactic => `(tactic| simp [evlisPrep1,evlisPrep2,evlisPrep3,
  FullCore.execute,SectorLisp.X86.execute,lodswData,readOperand,writeOperand,effectiveOffset,
  setReg,setIp,storeWord,setMemory])

theorem evlis_prep_frame (st : State) :
    (evlisPrep3 st).regs .sp = st.regs .sp-2-2 ∧
    (evlisPrep3 st).regs .di = st.regs .di ∧
    (evlisPrep3 st).regs .dx = st.regs .dx ∧
    (evlisPrep3 st).regs .cx = st.regs .cx ∧
    (evlisPrep3 st).regs .bx = st.regs .bx ∧
    (evlisPrep3 st).regs .bp = st.regs .bp ∧
    (evlisPrep3 st).segments = st.segments ∧ (evlisPrep3 st).flags = st.flags := by
  evlis_prep_simp

private theorem evlis_heap_read_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (cx : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,cx.trans rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

private theorem evlis_prep_ips {st : State} (entry : st.ip = 227) :
    (evlisPrep1 st).ip = 229 ∧ (evlisPrep2 st).ip = 231 ∧ (evlisPrep3 st).ip = 409 := by
  evlis_prep_simp
  rw [entry]
  decide

/-- All setup bytes are decoded from the fixed image. Source stack/code/heap
separation derives safety and representation after each store; the callee Eval
result is not part of this setup theorem. -/
theorem evlis_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 227)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 3 st (evlisPrep3 st) ∧ ArchitectureCore.Steps 3 st (evlisPrep3 st) ∧
    MachineHeap (evlisPrep3 st) heap next ∧ RuntimeCodeLoaded (evlisPrep3 st) ∧
    (evlisPrep3 st).ip = 409 ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = evlisPrep3 st) := by
  have pushLayout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have firstHeap := pairlis_push_heap rep pushLayout (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have firstCode := push_runtime_loaded loaded pushLayout (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have secondHeap : MachineHeap (evlisPrep2 st) heap next := evlis_heap_read_frame firstHeap rfl rfl rfl
  have secondCode : RuntimeCodeLoaded (evlisPrep2 st) := firstCode
  have secondStack : (evlisPrep2 st).regs .sp = st.regs .sp-2 := by evlis_prep_simp
  have stackNat : ((evlisPrep2 st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    rw [secondStack]
    exact word_decrement_toNat (st.regs .sp) 2 (by omega)
  have callLayout : StackWordLayout (evlisPrep2 st) ((evlisPrep2 st).regs .sp-2) :=
    stack_decrement_layout (st := evlisPrep2 st) cs ss 2
      (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  have finalHeap := pairlis_call_heap secondHeap callLayout (BitVec.ofNat 16 175) 3
  have finalCode := call_runtime_loaded secondCode callLayout (BitVec.ofNat 16 175) 3
  have ips := evlis_prep_ips entry
  have first : FullCore.step st = some (evlisPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.memory ⟨some .bx,some .di,0,.ds⟩))) (length := 2) loaded 227 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evlisPrep1 st) = some (evlisPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))) (length := 2) firstCode 229 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evlisPrep2 st) = some (evlisPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 175))) (length := 3) secondCode 231 3 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 3 st (evlisPrep3 st) := .succ first (.succ second (.succ third (.zero _)))
  exact ⟨trace,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    finalHeap,finalCode,ips.2.2,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- The two exact stores are the saved original tail and actual return IP234. -/
theorem evlis_prep_memory {st : State} (entry : st.ip = 227) :
    (evlisPrep3 st).memory = write16 (write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (loadWord st .ds (st.regs .bx+st.regs .di)))
      (physical (st.segments .ss) (st.regs .sp-2-2)) 234 := by
  evlis_prep_simp
  rw [entry]
  rfl

theorem evlis_prep_byte_frame {st : State} (entry : st.ip = 227) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-4) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) : (evlisPrep3 st).memory address = st.memory address := by
  have firstOffset := word_decrement_toNat (st.regs .sp) 2 (by omega)
  rw [← evlis_prep_word_two] at firstOffset
  have secondOffset := word_decrement_toNat (st.regs .sp-2) 2 (by rw [firstOffset]; omega)
  rw [← evlis_prep_word_two] at secondOffset
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,firstOffset]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,secondOffset,firstOffset]
    omega
  rw [evlis_prep_memory entry]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-4)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- The actual CALL pushes its next IP, which recursive Eval's RET must read. -/
theorem evlis_prep_return {st : State} (entry : st.ip = 227) :
    loadWord (evlisPrep3 st) .ss ((evlisPrep3 st).regs .sp) = 234 := by
  have callIp := (evlis_prep_ips entry).2.1
  change read16 (write16 (evlisPrep2 st).memory
    (physical ((evlisPrep2 st).segments .ss) ((evlisPrep2 st).regs .sp-2))
    ((evlisPrep2 st).ip+3))
    (physical ((evlisPrep2 st).segments .ss) ((evlisPrep2 st).regs .sp-2)) = 234
  rw [write16_at,callIp]
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_prep_frame
#print axioms SectorLisp.X86.evlis_prep_execution
#print axioms SectorLisp.X86.evlis_prep_memory
#print axioms SectorLisp.X86.evlis_prep_byte_frame
#print axioms SectorLisp.X86.evlis_prep_return
