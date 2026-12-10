import SectorLisp.X86.AssocRefinement

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- The actual Car entry at385 is followed by RET387. -/
def car1 (st : State) := execute (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩)) 2 st
def car2 (st : State) := execute .ret 1 (car1 st)

theorem car_result (st : State) :
    (car2 st).regs .ax = loadWord st .ds (st.regs .di) ∧
    (car2 st).ip = loadWord st .ss (st.regs .sp) ∧
    (car2 st).regs .sp = st.regs .sp+2 ∧
    (car2 st).memory = st.memory ∧ (car2 st).segments = st.segments ∧
    (car2 st).flags = st.flags ∧
    (∀ reg, reg ≠ .ax → reg ≠ .sp → (car2 st).regs reg = st.regs reg) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp [car1,car2,execute,readOperand,writeOperand,effectiveOffset,setReg,setIp]
  · intro reg apartAx apartSp
    cases reg <;> simp_all [car1,car2,execute,readOperand,writeOperand,effectiveOffset,setReg,setIp]

/-- The reused Assoc-site certificates cover precisely MOV385 and RET387.
Every extended architectural execution reads the same memory words. -/
theorem car_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 385) :
    FullCore.Steps 2 st (car2 st) ∧ ArchitectureCore.Steps 2 st (car2 st) ∧
    (∀ actual, ArchitectureCore.Steps 2 st actual → actual = car2 st) := by
  have firstCode : RuntimeCodeLoaded (car1 st) := loaded
  have firstIp : (car1 st).ip = 387 := by
    simp [car1,execute,writeOperand,setReg,setIp,entry]
  have first : FullCore.step st = some (car1 st) := assoc_site_step loaded .value entry
  have second : FullCore.step (car1 st) = some (car2 st) := assoc_site_step firstCode .ret firstIp
  have trace : FullCore.Steps 2 st (car2 st) := .succ first (.succ second (.zero _))
  exact ⟨trace,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

theorem car_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (car2 st) := by
  have frame := car_result st
  refine ⟨?_,rep.atomic,?_⟩
  · exact ⟨rep.heap.ds,rep.heap.capacity,
      (frame.2.2.2.2.2.2 .cx (by decide) (by decide)).trans rep.heap.frontier,
      rep.heap.domain,rep.heap.children,rep.heap.encoded⟩
  · exact (frame.2.2.2.2.2.2 .bp (by decide) (by decide)).trans rep.cache

/-- Typed CAR reads are tied to the current heap-aware fetch, including any
explicitly represented atomic fields. RET reads the real original SS:SP word. -/
theorem car_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {pointer value rest : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic pointer = some (value,rest))
    (pointerWord : st.regs .di = encodePtr pointer) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 385) :
    ArchitectureCore.Steps 2 st (car2 st) ∧
    AssocPost st (car2 st) semantic.data.heap semantic.data.next value ∧
    EvalMemoryRep semantic (car2 st) ∧
    (∀ actual, ArchitectureCore.Steps 2 st actual →
      AssocPost st actual semantic.data.heap semantic.data.next value ∧ EvalMemoryRep semantic actual) := by
  have words := assembly_fetch_words rep cell
  have frame := car_result st
  have representation := car_eval_memory rep
  have valueWord : (car2 st).regs .ax = encodePtr value := by
    rw [frame.1,pointerWord]
    exact words.2.1
  have post : AssocPost st (car2 st) semantic.data.heap semantic.data.next value :=
    ⟨representation.heap,valueWord,words.1.1,frame.2.1,frame.2.2.1,frame.2.2.2.1,
      frame.2.2.2.2.1,(fun reg apartAx _ _ apartSp => frame.2.2.2.2.2.2 reg apartAx apartSp),
      congrArg (fun flags => flags.direction) frame.2.2.2.2.2.1,
      congrArg (fun flags => flags.interrupt) frame.2.2.2.2.2.1,
      congrArg (fun flags => flags.trap) frame.2.2.2.2.2.1⟩
  have trace := car_steps loaded entry
  refine ⟨trace.2.1,post,representation,?_⟩
  intro actual observed
  rw [trace.2.2 actual observed]
  exact ⟨post,representation⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.car_result
#print axioms SectorLisp.X86.car_steps
#print axioms SectorLisp.X86.car_eval_memory
#print axioms SectorLisp.X86.car_execution
