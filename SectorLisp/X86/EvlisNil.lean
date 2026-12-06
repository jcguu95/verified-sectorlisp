import SectorLisp.X86.EvlisMachine
import SectorLisp.X86.EvlisRemainder

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def evlisNil1 (auxiliary : Bool) (st : State) := execute (.xchgReg .ax .di) 1 (evlisDispatch auxiliary st)
def evlisNil2 (auxiliary : Bool) (st : State) := execute .ret 1 (evlisNil1 auxiliary st)

private theorem evlis_nil_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ action tail ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem evlis_nil_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

/-- The shared NIL tail is two deterministic actual instructions. TEST's AF
choice remains in the prefix state and does not affect the returned NIL word. -/
theorem evlis_nil_suffix {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 223)
    (nil : st.regs .di = 0) (auxiliary : Bool) :
    FullCore.Steps 2 (evlisDispatch auxiliary st) (evlisNil2 auxiliary st) := by
  have frame := evlis_dispatch_frame auxiliary st
  have code : RuntimeCodeLoaded (evlisDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have target : (evlisDispatch auxiliary st).ip = 249 := by
    rw [evlis_dispatch_ip auxiliary entry,(evlis_test_zero auxiliary st).mpr nil]
    rfl
  have first : FullCore.step (evlisDispatch auxiliary st) = some (evlisNil1 auxiliary st) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .di)) (length := 1) code 249 1 target (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondCode : RuntimeCodeLoaded (evlisNil1 auxiliary st) := code
  have secondIp : (evlisNil1 auxiliary st).ip = 250 := by
    change (evlisDispatch auxiliary st).ip+1=250
    rw [target]
    rfl
  have second : FullCore.step (evlisNil1 auxiliary st) = some (evlisNil2 auxiliary st) := by
    apply FullCore.runtime_step_window (instruction := .core .ret) (length := 1) secondCode 250 1 secondIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  exact .succ first (.succ second (.zero _))

/-- The complete NIL output satisfies the common procedure frame. Every
caller word is preserved because the complete path performs no stores. -/
theorem evlis_nil_procedure_post {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st) (nil : st.regs .di = 0)
    (auxiliary : Bool) : EvlisProcedurePost semantic semantic st (evlisNil2 auxiliary st) (.atom 0) := by
  have frame := evlis_dispatch_frame auxiliary st
  have memory : (evlisNil2 auxiliary st).memory = st.memory := frame.memory
  have segments : (evlisNil2 auxiliary st).segments = st.segments := frame.segments
  have cx : (evlisNil2 auxiliary st).regs .cx = st.regs .cx := by
    simp [evlisNil2,evlisNil1,SectorLisp.X86.execute,setReg,setIp,frame.registers]
  have bp : (evlisNil2 auxiliary st).regs .bp = st.regs .bp := by
    simp [evlisNil2,evlisNil1,SectorLisp.X86.execute,setReg,setIp,frame.registers]
  have outputRep : EvalMemoryRep semantic (evlisNil2 auxiliary st) := by
    refine ⟨?_,?_,bp.trans rep.cache⟩
    · refine ⟨(congrFun segments .ds).trans rep.heap.ds,rep.heap.capacity,cx.trans rep.heap.frontier,
        rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr cell
      simpa [MachineCell,loadWord,memory,segments] using rep.heap.encoded address car cdr cell
    · apply atomic_fields_frame rep.atomic rep.heap.ds (congrFun segments .ds)
      · intro symbol car cdr found distance bounded
        rw [memory]
      · intro symbol car cdr found
        exact (rep.atomic symbol car cdr found).2.1
  have post : AssocPost st (evlisNil2 auxiliary st) semantic.data.heap semantic.data.next (.atom 0) := by
    refine ⟨outputRep.heap,?_,by change 0 < 32768; decide,?_,?_,memory,segments,?_,?_,?_,?_⟩
    · simp [evlisNil2,evlisNil1,SectorLisp.X86.execute,setReg,setIp,frame.registers,nil,encodePtr]
    · simp [evlisNil2,evlisNil1,SectorLisp.X86.execute,setReg,setIp,frame.registers,frame.memory,frame.segments,loadWord]
    · simp [evlisNil2,evlisNil1,SectorLisp.X86.execute,setReg,setIp,frame.registers]
    · intro reg notAx notDi notSi notSp
      simp [evlisNil2,evlisNil1,SectorLisp.X86.execute,setReg,setIp,frame.registers,notAx,notDi,notSp]
    · exact frame.direction
    · exact frame.interrupt
    · exact frame.trap
  exact eval_readonly_procedure_post loaded post outputRep

/-- Complete concrete Evlis NIL base: all actual four-step traces refine the
original assembly NIL semantic rule, with the real stack return and frame. -/
theorem evlis_nil_execution {effects : AssemblyLisp.PrimitiveEffects} {semantic : AssemblyLisp.EvalState}
    {st : State} {environment : Ptr} (rep : EvalMemoryRep semantic st) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 223) (nil : st.regs .di = 0) :
    (∀ auxiliary, ArchitectureCore.Steps 4 st (evlisNil2 auxiliary st) ∧
      EvlisProcedurePost semantic semantic st (evlisNil2 auxiliary st) (.atom 0) ∧
      AssemblyLisp.Evlis effects semantic (.atom 0) environment semantic (.atom 0) []) ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → EvlisProcedurePost semantic semantic st actual (.atom 0) ∧
      AssemblyLisp.Evlis effects semantic (.atom 0) environment semantic (.atom 0) []) := by
  constructor
  · intro auxiliary
    have suffix := evlis_nil_suffix loaded entry nil auxiliary
    exact ⟨evlis_nil_append (evlis_dispatch_steps loaded entry auxiliary)
      (ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift suffix))),
      evlis_nil_procedure_post rep loaded nil auxiliary,.nil _ _⟩
  · intro actual observed
    obtain ⟨middle,prefixRun,suffixRun⟩ := evlis_nil_split (n := 2) (m := 2) observed
    obtain ⟨auxiliary,same⟩ := evlis_dispatch_actual loaded entry prefixRun
    cases same
    have equal := ArchitectureCore.full_trace_exact (evlis_nil_suffix loaded entry nil auxiliary) suffixRun
    rw [equal]
    exact ⟨evlis_nil_procedure_post rep loaded nil auxiliary,.nil _ _⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_nil_suffix
#print axioms SectorLisp.X86.evlis_nil_procedure_post
#print axioms SectorLisp.X86.evlis_nil_execution
