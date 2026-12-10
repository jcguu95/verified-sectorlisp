import SectorLisp.X86.AssemblyFrame
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def getObjectCompare (st : State) := execute (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))) 2 st
def getObjectDispatch (st : State) := execute (.branch .equal (BitVec.ofNat 16 99)) 2 (getObjectCompare st)

structure GetObjectDispatchPost (before out : State) : Prop where
  entry : out.ip = if readByteReg before .al = BitVec.ofNat 8 40 then 288 else 189
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : out.regs = before.regs
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem get_object_branch_frame (st : State) (displacementWord : Word) :
    let out := execute (.branch .equal displacementWord) 2 st
    out.memory=st.memory ∧ out.segments=st.segments ∧ out.regs=st.regs ∧ out.flags=st.flags := by
  by_cases taken : conditionHolds st.flags .equal = true
  · simp [execute,setIp,taken]
  · simp [execute,setIp,taken]

private theorem get_object_zero (st : State) :
    (getObjectCompare st).flags.zero = true ↔ readByteReg st .al = BitVec.ofNat 8 40 := by
  change ((readByteReg st .al-BitVec.ofNat 8 40) == 0) = true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have bound := (readByteReg st .al).isLt
    simp only [BitVec.toNat_sub,show (BitVec.ofNat 8 40).toNat=40 from by decide,
      show (0 : Byte).toNat=0 from by decide] at numeric ⊢
    omega
  · intro equal
    rw [equal]
    decide

/-- Actual CMP AL,'('185 / JE187 targets GetList288 only for the real
opening byte; every other byte reaches Intern189. Exact consumed-prefix
certificates protect writable fetch lookahead. No successful token/reader
state, branch flag or BIOS result is assumed. -/
theorem get_object_dispatch_execution {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip = 185) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (getObjectDispatch st) ∧ BiosExecution 2 st (getObjectDispatch st) world world [] ∧
      RuntimeCodeLoaded (getObjectDispatch st) ∧ GetObjectDispatchPost st (getObjectDispatch st) ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → BiosExecution 2 st actual world world [] ∧
        RuntimeCodeLoaded actual ∧ GetObjectDispatchPost st actual) := by
  have compareIp : (getObjectCompare st).ip=187 := by change st.ip+2=187; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (getObjectCompare st) := code
  have compareStep : FullCore.step st=some (getObjectCompare st) := by
    apply FullCore.runtime_step_window (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))
      (length := 2) code 185 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have branchStep : FullCore.step (getObjectCompare st)=some (getObjectDispatch st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (BitVec.ofNat 16 99)))
      (length := 2) compareCode 187 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 2 st (getObjectDispatch st) := .succ compareStep (.succ branchStep (.zero _))
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  have frame := get_object_branch_frame (getObjectCompare st) (BitVec.ofNat 16 99)
  have target : (getObjectDispatch st).ip = if readByteReg st .al = BitVec.ofNat 8 40 then 288 else 189 := by
    by_cases opening : readByteReg st .al=BitVec.ofNat 8 40
    · have zero := (get_object_zero st).mpr opening
      unfold getObjectDispatch
      simp only [execute,conditionHolds,zero,setIp,if_pos opening]
      rw [compareIp]
      rfl
    · have zero : (getObjectCompare st).flags.zero=false := by
        cases flag : (getObjectCompare st).flags.zero with
        | false => rfl
        | true => exact False.elim (opening ((get_object_zero st).mp flag))
      unfold getObjectDispatch
      simp only [execute,conditionHolds,zero,setIp,if_neg opening]
      rw [compareIp]
      rfl
  have post : GetObjectDispatchPost st (getObjectDispatch st) :=
    ⟨target,frame.1,frame.2.1,frame.2.2.1,
      congrArg (fun flags => flags.direction) frame.2.2.2,
      congrArg (fun flags => flags.interrupt) frame.2.2.2,
      congrArg (fun flags => flags.trap) frame.2.2.2⟩
  have outCode : RuntimeCodeLoaded (getObjectDispatch st) := by
    intro i inside
    simpa only [post.memory,post.segments] using code i inside
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,outCode,post,fun actual observed => by
    rw [ArchitectureCore.full_trace_exact full observed]
    exact ⟨bios,outCode,post⟩⟩

/-- Reader dispatch retains the full represented heap/frontier/atomic/cache,
not just its code bytes. This connects either real entry to its procedure
contract, without claiming GetToken's BIOS/input semantics. -/
theorem get_object_dispatch_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : GetObjectDispatchPost before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(congrFun post.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun post.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_dispatch_execution
#print axioms SectorLisp.X86.get_object_dispatch_eval_memory
