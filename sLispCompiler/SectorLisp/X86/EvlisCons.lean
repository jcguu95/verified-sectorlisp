import SectorLisp.X86.EvlisTailFrames
import SectorLisp.X86.PairlisFirstCons

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

/-- The actual xCons POP at239, followed by all six Cons instructions. -/
def evlisConsPop (st : State) := execute (.pop .di) 1 st
def evlisCons (st : State) := cons6 (evlisConsPop st)

theorem evlis_cons_pop_rep {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (evlisConsPop st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,rep.heap.encoded⟩

structure EvlisConsPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (headValue tailValues : Ptr) : Prop where
  representation : EvalMemoryRep (AssemblyLisp.alloc semantic headValue tailValues) out
  code : RuntimeCodeLoaded out
  resultWord : out.regs .ax = encodePtr (.cell semantic.data.next)
  resultBound : PtrInHeap (semantic.data.next+1) (.cell semantic.data.next)
  returned : out.ip = loadWord before .ss (before.regs .sp+2)
  stack : out.regs .sp = before.regs .sp+4
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  callerWords : ∀ offset : Word, (before.regs .sp).toNat+2 ≤ offset.toNat →
    offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset
  oldHeap : OldAgree semantic.data.heap (AssemblyLisp.alloc semantic headValue tailValues).data.heap semantic.data.next

/-- The actual saved head word becomes Cons's CAR, while recursive Evlis's
AX result becomes its CDR. Representation of the new cell follows from the two
real heap stores; no allocated result is assumed as an input postcondition. -/
theorem evlis_cons_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {headValue tailValues : Ptr} (rep : EvalMemoryRep semantic st)
    (savedHead : loadWord st .ss (st.regs .sp) = encodePtr headValue)
    (tailWord : st.regs .ax = encodePtr tailValues)
    (headBound : PtrInHeap semantic.data.next headValue) (tailBound : PtrInHeap semantic.data.next tailValues)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 239)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3 < 32768) :
    FullCore.Steps 7 st (evlisCons st) ∧ ArchitectureCore.Steps 7 st (evlisCons st) ∧
      EvlisConsPost semantic st (evlisCons st) headValue tailValues ∧
      (∀ actual, ArchitectureCore.Steps 7 st actual → EvlisConsPost semantic st actual headValue tailValues) := by
  have popRep := evlis_cons_pop_rep rep
  have popCode : RuntimeCodeLoaded (evlisConsPop st) := loaded
  have popEntry : (evlisConsPop st).ip = 240 := by
    change st.ip+1=240
    rw [entry]
    rfl
  have popStack : (evlisConsPop st).regs .sp = st.regs .sp+2 := rfl
  have stackNat : ((evlisConsPop st).regs .sp).toNat = (st.regs .sp).toNat+2 := by
    rw [popStack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have bounded := (st.regs .sp).isLt
    omega
  have layout := machineHeap_cons_layout popRep.heap room cs ss bx
    (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  have car : (evlisConsPop st).regs .di = encodePtr headValue := savedHead
  have cdr : (evlisConsPop st).regs .ax = encodePtr tailValues := tailWord
  have run := eval_cons_execution popRep popCode popEntry layout room car cdr headBound tailBound
  have popStep : FullCore.step st = some (evlisConsPop st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di)) (length := 1) loaded 239 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have consTrace := FullCore.core_steps_lift (cons_runtime_steps popCode popEntry (cons_space_of_layout layout))
  have full : FullCore.Steps 7 st (evlisCons st) := .succ popStep consTrace
  have code := (cons_runtime_loaded popCode (cons_space_of_layout layout)).2.2.2.2.2
  have stack : (evlisCons st).regs .sp = st.regs .sp+4 := by
    change (cons6 (evlisConsPop st)).regs .sp = st.regs .sp+4
    rw [cons6_regs,popStack]
    simp only [show (4 : Word)=2+2 from by decide,BitVec.add_assoc]
  have post : EvlisConsPost semantic st (evlisCons st) headValue tailValues := by
    refine ⟨run.2.1,code,run.2.2.1,by change semantic.data.next < semantic.data.next+1; omega,
      run.2.2.2,stack,cons6_regs (evlisConsPop st) .dx,cons6_regs (evlisConsPop st) .bx,
      rfl,cons_flags (evlisConsPop st),?_,?_⟩
    · intro offset above bounded
      exact pairlis_cons_lower_word layout bounded
    · intro address below
      simp [AssemblyLisp.alloc,Lisp.alloc,write,Nat.ne_of_lt below]
  refine ⟨full,ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)),post,?_⟩
  intro actual observed
  rw [ArchitectureCore.full_trace_exact full observed]
  exact post

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_cons_pop_rep
#print axioms SectorLisp.X86.evlis_cons_execution
