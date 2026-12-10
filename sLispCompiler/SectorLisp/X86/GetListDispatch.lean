import SectorLisp.X86.AssemblyFrame
import SectorLisp.X86.GetListSites
import SectorLisp.X86.BiosExecution
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86

set_option autoImplicit false

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def getListCompare (st : State) := execute (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 41))) 2 st
def getListDispatch (st : State) := execute (.branch .equal (BitVec.ofNat 16 76)) 2 (getListCompare st)

structure GetListDispatchPost (before out : State) : Prop where
  entry : out.ip = if readByteReg before .al = BitVec.ofNat 8 41 then 371 else 295
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : out.regs = before.regs
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem get_list_branch_frame (st : State) (displacementWord : Word) :
    let out := execute (.branch .equal displacementWord) 2 st
    out.memory=st.memory ∧ out.segments=st.segments ∧ out.regs=st.regs ∧ out.flags=st.flags := by
  by_cases taken : conditionHolds st.flags .equal = true
  · simp [execute,setIp,taken]
  · simp [execute,setIp,taken]

private theorem get_list_zero (st : State) :
    (getListCompare st).flags.zero = true ↔ readByteReg st .al = BitVec.ofNat 8 41 := by
  change ((readByteReg st .al-BitVec.ofNat 8 41) == 0) = true ↔ _
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have numeric := congrArg BitVec.toNat equal
    have bound := (readByteReg st .al).isLt
    simp only [BitVec.toNat_sub,show (BitVec.ofNat 8 41).toNat=41 from by decide,
      show (0 : Byte).toNat=0 from by decide] at numeric ⊢
    omega
  · intro equal
    rw [equal]
    decide

/-- Actual CMP AL,')'291 / JE293 targets shared NIL return371 for the real
closing byte; every other byte reaches GetObject-call295. Exact consumed-prefix
certificates protect writable fetch lookahead. No successful token/reader
state, branch flag or BIOS result is assumed. -/
theorem get_list_dispatch_execution {st : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip = 291) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (getListDispatch st) ∧ BiosExecution 2 st (getListDispatch st) world world [] ∧
      RuntimeCodeLoaded (getListDispatch st) ∧ GetListDispatchPost st (getListDispatch st) ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → BiosExecution 2 st actual world world [] ∧
        RuntimeCodeLoaded actual ∧ GetListDispatchPost st actual) := by
  have compareIp : (getListCompare st).ip=293 := by change st.ip+2=293; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (getListCompare st) := code
  have compareStep : FullCore.step st=some (getListCompare st) := by
    apply FullCore.runtime_step_window (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 41))))
      (length := 2) code 291 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have branchStep : FullCore.step (getListCompare st)=some (getListDispatch st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (BitVec.ofNat 16 76)))
      (length := 2) compareCode 293 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 2 st (getListDispatch st) := .succ compareStep (.succ branchStep (.zero _))
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  have frame := get_list_branch_frame (getListCompare st) (BitVec.ofNat 16 76)
  have target : (getListDispatch st).ip = if readByteReg st .al = BitVec.ofNat 8 41 then 371 else 295 := by
    by_cases opening : readByteReg st .al=BitVec.ofNat 8 41
    · have zero := (get_list_zero st).mpr opening
      unfold getListDispatch
      simp only [execute,conditionHolds,zero,setIp,if_pos opening]
      rw [compareIp]
      rfl
    · have zero : (getListCompare st).flags.zero=false := by
        cases flag : (getListCompare st).flags.zero with
        | false => rfl
        | true => exact False.elim (opening ((get_list_zero st).mp flag))
      unfold getListDispatch
      simp only [execute,conditionHolds,zero,setIp,if_neg opening]
      rw [compareIp]
      rfl
  have post : GetListDispatchPost st (getListDispatch st) :=
    ⟨target,frame.1,frame.2.1,frame.2.2.1,
      congrArg (fun flags => flags.direction) frame.2.2.2,
      congrArg (fun flags => flags.interrupt) frame.2.2.2,
      congrArg (fun flags => flags.trap) frame.2.2.2⟩
  have outCode : RuntimeCodeLoaded (getListDispatch st) := by
    intro i inside
    simpa only [post.memory,post.segments] using code i inside
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,outCode,post,fun actual observed => by
    rw [ArchitectureCore.full_trace_exact full observed]
    exact ⟨bios,outCode,post⟩⟩

/-- Reader dispatch retains the full represented heap/frontier/atomic/cache,
not just its code bytes. This connects either real entry to its procedure
contract, without claiming GetToken's BIOS/input semantics. -/
theorem get_list_dispatch_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : GetListDispatchPost before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(congrFun post.registers .bp).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (congrFun post.registers .cx).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined

private theorem list_dispatch_until_nonempty {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (active : ¬halt st) (run : BiosExecutionUntil halt count st out world after events) : count≠0 := by
  intro zero
  subst count
  have stopped := bios_until_stopped run
  have steps := bios_until_steps run
  cases steps
  exact active stopped

/-- The SAME admitted GetList trace supplies its actual closing CMP/JE
pair and the remaining guarded tail. Only operational boundary guards are
inputs; no selected target or semantic token is supplied. -/
theorem get_list_until_dispatch {halt : State → Prop} {count : Nat} {st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=291)
    (active : ¬halt st) (compareActive : ¬halt (getListCompare st))
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix halt 2 st (getListDispatch st) world world [] ∧
      BiosExecutionUntil halt remaining (getListDispatch st) out world after events ∧
      ArchitectureCore.Steps 2 st (getListDispatch st) ∧
      RuntimeCodeLoaded (getListDispatch st) ∧ GetListDispatchPost st (getListDispatch st) := by
  obtain ⟨firstAux,firstCount,firstCost,firstTail⟩ := get_list_until_cpu_head code .closeCompare entry
    (list_dispatch_until_nonempty active run) run
  have firstFixed : RuntimeCore.execute firstAux (getListSiteInstruction .closeCompare) 2 st=getListCompare st := rfl
  simp only [getListSiteLength] at firstTail
  rw [firstFixed] at firstTail
  have compareCode : RuntimeCodeLoaded (getListCompare st) := code
  have compareEntry : (getListCompare st).ip=293 := by
    change st.ip+2=293
    rw [entry]
    rfl
  obtain ⟨secondAux,remaining,secondCost,tail⟩ := get_list_until_cpu_head compareCode .closeBranch compareEntry
    (list_dispatch_until_nonempty compareActive firstTail) firstTail
  have secondFixed : RuntimeCore.execute secondAux (getListSiteInstruction .closeBranch) 2 (getListCompare st)=getListDispatch st := rfl
  simp only [getListSiteLength] at tail
  rw [secondFixed] at tail
  have first : RuntimeCore.Step st (getListCompare st) :=
    ⟨false,get_list_site_step code .closeCompare entry false⟩
  have second : RuntimeCore.Step (getListCompare st) (getListDispatch st) :=
    ⟨false,get_list_site_step compareCode .closeBranch compareEntry false⟩
  have guarded : BiosExecutionPrefix halt 2 st (getListDispatch st) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append (bios_prefix_cpu_one active first world)
      (bios_prefix_cpu_one compareActive second world)
  have full := get_list_dispatch_execution code entry world
  exact ⟨remaining,by omega,guarded,tail,full.1,full.2.2.1,full.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_dispatch_execution
#print axioms SectorLisp.X86.get_list_dispatch_eval_memory

#print axioms SectorLisp.X86.get_list_until_dispatch
