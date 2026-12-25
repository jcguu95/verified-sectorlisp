import SectorLisp.X86.EvalApplicationFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem eval_apply_add_sub (word increment : Word) : word+increment-increment=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have incrementBound := increment.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Actual Evlis-return continuation: put values in SI, POP the saved
function into AX, then CALL Apply. The CALL replaces the consumed function slot. -/
def evalApplyPrep1 (st : State) := execute (.xchgReg .ax .si) 1 st
def evalApplyPrep2 (st : State) := execute (.pop .ax) 1 (evalApplyPrep1 st)
def evalApplyPrep3 (st : State) := execute (.callRelative (BitVec.ofNat 16 65430)) 3 (evalApplyPrep2 st)

macro "eval_apply_prep_simp" : tactic => `(tactic| simp [evalApplyPrep1,evalApplyPrep2,evalApplyPrep3,
  SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp,storeWord,setMemory,loadWord,eval_apply_add_sub])

theorem eval_apply_prep_frame (st : State) :
    (evalApplyPrep3 st).regs .ax = loadWord st .ss (st.regs .sp) ∧
    (evalApplyPrep3 st).regs .si = st.regs .ax ∧
    (evalApplyPrep3 st).regs .sp = st.regs .sp ∧
    (evalApplyPrep3 st).regs .di = st.regs .di ∧
    (evalApplyPrep3 st).regs .dx = st.regs .dx ∧
    (evalApplyPrep3 st).regs .cx = st.regs .cx ∧
    (evalApplyPrep3 st).regs .bx = st.regs .bx ∧
    (evalApplyPrep3 st).regs .bp = st.regs .bp ∧
    (evalApplyPrep3 st).segments = st.segments ∧ (evalApplyPrep3 st).flags = st.flags := by
  eval_apply_prep_simp

private theorem eval_apply_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap before heap next) (memory : after.memory = before.memory)
    (segments : after.segments = before.segments) (cx : after.regs .cx = before.regs .cx) :
    MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans rep.ds,rep.capacity,cx.trans rep.frontier,rep.domain,rep.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using rep.encoded address car cdr cell

private theorem eval_apply_prep_ips {st : State} (entry : st.ip = 435) :
    (evalApplyPrep1 st).ip = 436 ∧ (evalApplyPrep2 st).ip = 437 ∧ (evalApplyPrep3 st).ip = 334 := by
  eval_apply_prep_simp
  rw [entry]
  decide

/-- All three fixed-byte instructions execute; the POP reads the actual saved
function before CALL writes return440 into that same slot. Heap/code safety
comes from the bounded real stack store, not an assumed Apply result. -/
theorem eval_apply_prep_execution {st : State} {heap : Heap} {next : Nat}
    (rep : MachineHeap st heap next) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 435)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768) :
    FullCore.Steps 3 st (evalApplyPrep3 st) ∧ ArchitectureCore.Steps 3 st (evalApplyPrep3 st) ∧
    MachineHeap (evalApplyPrep3 st) heap next ∧ RuntimeCodeLoaded (evalApplyPrep3 st) ∧
    (evalApplyPrep3 st).ip = 334 ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = evalApplyPrep3 st) := by
  have firstHeap : MachineHeap (evalApplyPrep1 st) heap next := eval_apply_heap_frame rep rfl rfl rfl
  have firstCode : RuntimeCodeLoaded (evalApplyPrep1 st) := loaded
  have secondHeap : MachineHeap (evalApplyPrep2 st) heap next := eval_apply_heap_frame firstHeap rfl rfl rfl
  have secondCode : RuntimeCodeLoaded (evalApplyPrep2 st) := firstCode
  have secondStack : (evalApplyPrep2 st).regs .sp = st.regs .sp+2 := by eval_apply_prep_simp
  have layout : StackWordLayout (evalApplyPrep2 st) ((evalApplyPrep2 st).regs .sp-2) := by
    refine ⟨cs,ss,?_,?_⟩
    · rw [secondStack,eval_apply_add_sub]
      exact lower
    · rw [secondStack,eval_apply_add_sub]
      omega
  have finalHeap := pairlis_call_heap secondHeap layout (BitVec.ofNat 16 65430) 3
  have finalCode := call_runtime_loaded secondCode layout (BitVec.ofNat 16 65430) 3
  have ips := eval_apply_prep_ips entry
  have first : FullCore.step st = some (evalApplyPrep1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .si)) (length := 1) loaded 435 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evalApplyPrep1 st) = some (evalApplyPrep2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .ax)) (length := 1) firstCode 436 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evalApplyPrep2 st) = some (evalApplyPrep3 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65430))) (length := 3) secondCode 437 3 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 3 st (evalApplyPrep3 st) := .succ first (.succ second (.succ third (.zero _)))
  exact ⟨trace,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    finalHeap,finalCode,ips.2.2,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- CALL consumes the former function slot as its actual return slot. -/
theorem eval_apply_prep_memory {st : State} (entry : st.ip = 435) :
    (evalApplyPrep3 st).memory = write16 st.memory (physical (st.segments .ss) (st.regs .sp)) 440 := by
  eval_apply_prep_simp
  rw [entry]
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_apply_prep_frame
#print axioms SectorLisp.X86.eval_apply_prep_execution
#print axioms SectorLisp.X86.eval_apply_prep_memory
