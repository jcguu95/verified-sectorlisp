import SectorLisp.X86.AssemblyRep
import SectorLisp.X86.PairlisFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem application_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

/-- Actual general-application setup at429..432: save environment, heap
mark and function, then CALL Evlis. No Evlis/Apply/GC result is assumed. -/
def evalApplicationPrep1 (st : State) := execute (.push (.reg .dx)) 1 st
def evalApplicationPrep2 (st : State) := execute (.push (.reg .cx)) 1 (evalApplicationPrep1 st)
def evalApplicationPrep3 (st : State) := execute (.push (.reg .ax)) 1 (evalApplicationPrep2 st)
def evalApplicationPrep4 (st : State) := execute (.callRelative (BitVec.ofNat 16 65324)) 3 (evalApplicationPrep3 st)

macro "eval_application_prep_simp" : tactic => `(tactic| simp [evalApplicationPrep1,evalApplicationPrep2,evalApplicationPrep3,evalApplicationPrep4,
  FullCore.execute,SectorLisp.X86.execute,lodswData,readOperand,writeOperand,effectiveOffset,
  setReg,setIp,storeWord,setMemory])

theorem eval_application_prep_frame (st : State) :
    (evalApplicationPrep4 st).regs .sp = st.regs .sp-2-2-2-2 ∧
    (evalApplicationPrep4 st).regs .di = st.regs .di ∧
    (evalApplicationPrep4 st).regs .dx = st.regs .dx ∧
    (evalApplicationPrep4 st).regs .cx = st.regs .cx ∧
    (evalApplicationPrep4 st).regs .bx = st.regs .bx ∧
    (evalApplicationPrep4 st).regs .bp = st.regs .bp ∧
    (evalApplicationPrep4 st).segments = st.segments ∧ (evalApplicationPrep4 st).flags = st.flags := by
  eval_application_prep_simp

private theorem eval_application_prep_ips {st : State} (entry : st.ip = 429) :
    (evalApplicationPrep1 st).ip = 430 ∧ (evalApplicationPrep2 st).ip = 431 ∧
    (evalApplicationPrep3 st).ip = 432 ∧ (evalApplicationPrep4 st).ip = 223 := by
  eval_application_prep_simp
  rw [entry]
  decide

/-- All setup bytes are decoded from the fixed image. Source stack/code/heap
separation derives safety and representation after each store; the callee Evlis
result is not part of this setup theorem. -/
theorem eval_application_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 429)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768) :
    FullCore.Steps 4 st (evalApplicationPrep4 st) ∧ ArchitectureCore.Steps 4 st (evalApplicationPrep4 st) ∧
    MachineHeap (evalApplicationPrep4 st) heap next ∧ RuntimeCodeLoaded (evalApplicationPrep4 st) ∧
    (evalApplicationPrep4 st).ip = 223 ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = evalApplicationPrep4 st) := by
  have firstLayout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have firstHeap := pairlis_push_heap rep firstLayout (.reg .dx) 1
  have firstCode := push_runtime_loaded loaded firstLayout (.reg .dx) 1
  have firstNat : ((evalApplicationPrep1 st).regs .sp).toNat = (st.regs .sp).toNat-2 := by
    change (st.regs .sp-2).toNat = _
    exact application_decrement (st.regs .sp) (by omega)
  have secondLayout : StackWordLayout (evalApplicationPrep1 st) ((evalApplicationPrep1 st).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep1 st) cs ss 2 (by rw [firstNat]; omega) (by rw [firstNat]; omega)
  have secondHeap := pairlis_push_heap firstHeap secondLayout (.reg .cx) 1
  have secondCode := push_runtime_loaded firstCode secondLayout (.reg .cx) 1
  have secondNat : ((evalApplicationPrep2 st).regs .sp).toNat = (st.regs .sp).toNat-4 := by
    change (((evalApplicationPrep1 st).regs .sp)-2).toNat = _
    rw [application_decrement _ (by rw [firstNat]; omega),firstNat]
    omega
  have thirdLayout : StackWordLayout (evalApplicationPrep2 st) ((evalApplicationPrep2 st).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep2 st) cs ss 2 (by rw [secondNat]; omega) (by rw [secondNat]; omega)
  have thirdHeap := pairlis_push_heap secondHeap thirdLayout (.reg .ax) 1
  have thirdCode := push_runtime_loaded secondCode thirdLayout (.reg .ax) 1
  have thirdNat : ((evalApplicationPrep3 st).regs .sp).toNat = (st.regs .sp).toNat-6 := by
    change (((evalApplicationPrep2 st).regs .sp)-2).toNat = _
    rw [application_decrement _ (by rw [secondNat]; omega),secondNat]
    omega
  have callLayout : StackWordLayout (evalApplicationPrep3 st) ((evalApplicationPrep3 st).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep3 st) cs ss 2 (by rw [thirdNat]; omega) (by rw [thirdNat]; omega)
  have finalHeap := pairlis_call_heap thirdHeap callLayout (BitVec.ofNat 16 65324) 3
  have finalCode := call_runtime_loaded thirdCode callLayout (BitVec.ofNat 16 65324) 3
  have ips := eval_application_prep_ips entry
  have first : FullCore.step st = some (evalApplicationPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .dx))) (length := 1) loaded 429 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evalApplicationPrep1 st) = some (evalApplicationPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .cx))) (length := 1) firstCode 430 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evalApplicationPrep2 st) = some (evalApplicationPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .ax))) (length := 1) secondCode 431 1 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourth : FullCore.step (evalApplicationPrep3 st) = some (evalApplicationPrep4 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65324))) (length := 3) thirdCode 432 3 ips.2.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 4 st (evalApplicationPrep4 st) := .succ first (.succ second (.succ third (.succ fourth (.zero _))))
  exact ⟨trace,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    finalHeap,finalCode,ips.2.2.2,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- Four exact stack stores: environment, mark, function and return435. -/
theorem eval_application_prep_memory {st : State} (entry : st.ip = 429) :
    (evalApplicationPrep4 st).memory = write16 (write16 (write16 (write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (st.regs .dx))
      (physical (st.segments .ss) (st.regs .sp-2-2)) (st.regs .cx))
      (physical (st.segments .ss) (st.regs .sp-2-2-2)) (st.regs .ax))
      (physical (st.segments .ss) (st.regs .sp-2-2-2-2)) 435 := by
  eval_application_prep_simp
  rw [entry]
  rfl

/-- All bytes outside the actual eight-byte stack interval survive. -/
theorem eval_application_prep_byte_frame {st : State} (entry : st.ip = 429) (ss : st.segments .ss = 0x7c0)
    (lower : 520 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-8) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (evalApplicationPrep4 st).memory address = st.memory address := by
  have firstOffset := application_decrement (st.regs .sp) (by omega)
  have secondOffset := application_decrement (st.regs .sp-2) (by rw [firstOffset]; omega)
  have thirdOffset := application_decrement (st.regs .sp-2-2) (by rw [secondOffset,firstOffset]; omega)
  have fourthOffset := application_decrement (st.regs .sp-2-2-2) (by rw [thirdOffset,secondOffset,firstOffset]; omega)
  have first : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,firstOffset]
  have second : (physical (st.segments .ss) (st.regs .sp-2-2)).toNat = 31744+((st.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat,secondOffset,firstOffset]
    omega
  have third : (physical (st.segments .ss) (st.regs .sp-2-2-2)).toNat = 31744+((st.regs .sp).toNat-6) := by
    rw [ss,physical_boot_toNat,thirdOffset,secondOffset,firstOffset]
    omega
  have fourth : (physical (st.segments .ss) (st.regs .sp-2-2-2-2)).toNat = 31744+((st.regs .sp).toNat-8) := by
    rw [ss,physical_boot_toNat,fourthOffset,thirdOffset,secondOffset,firstOffset]
    omega
  rw [eval_application_prep_memory entry]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2-2-2))
    (lower := 31744+((st.regs .sp).toNat-8)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [fourth]; omega) (by rw [fourth]; omega) (by rw [fourth]; omega) outside]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2-2))
    (lower := 31744+((st.regs .sp).toNat-8)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [third]; omega) (by rw [third]; omega) (by rw [third]; omega) outside]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2-2))
    (lower := 31744+((st.regs .sp).toNat-8)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [second]; omega) (by rw [second]; omega) (by rw [second]; omega) outside]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-8)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [first]; omega) (by rw [first]; omega) (by rw [first]; omega) outside

/-- The actual CALL pushes its next IP, which recursive Evlis's RET must read. -/
theorem eval_application_prep_return {st : State} (entry : st.ip = 429) :
    loadWord (evalApplicationPrep4 st) .ss ((evalApplicationPrep4 st).regs .sp) = 435 := by
  have callIp := (eval_application_prep_ips entry).2.2.1
  change read16 (write16 (evalApplicationPrep3 st).memory
    (physical ((evalApplicationPrep3 st).segments .ss) ((evalApplicationPrep3 st).regs .sp-2))
    ((evalApplicationPrep3 st).ip+3))
    (physical ((evalApplicationPrep3 st).segments .ss) ((evalApplicationPrep3 st).regs .sp-2)) = 435
  rw [write16_at,callIp]
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_prep_frame
#print axioms SectorLisp.X86.eval_application_prep_execution
#print axioms SectorLisp.X86.eval_application_prep_memory
#print axioms SectorLisp.X86.eval_application_prep_byte_frame
#print axioms SectorLisp.X86.eval_application_prep_return
