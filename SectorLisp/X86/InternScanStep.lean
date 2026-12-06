import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- SCASB's zero flag is derived from the byte actually read at ES:DI.
This applies to Intern's zero accumulator and does not assume a string result. -/
theorem intern_scasb_zero {st : State} (zero : readByteReg st .al = 0) :
    (scasbData st).flags.zero = true ↔ st.memory (physical (st.segments .es) (st.regs .di)) = 0 := by
  change (((readByteReg st .al-st.memory (physical (st.segments .es) (st.regs .di))) == 0)=true) ↔ _
  rw [zero]
  simp only [beq_iff_eq]
  constructor
  · intro equal
    apply BitVec.eq_of_toNat_eq
    have number := congrArg BitVec.toNat equal
    have bound := (st.memory (physical (st.segments .es) (st.regs .di))).isLt
    simp only [BitVec.toNat_sub,show (0 : Byte).toNat=0 from by decide] at number
    change (st.memory (physical (st.segments .es) (st.regs .di))).toNat = 0
    omega
  · intro equal
    rw [equal]
    decide

def internScan1 (st : State) := FullCore.execute .scasb 1 st
def internScan2 (st : State) := execute (.branch .notEqual (BitVec.ofNat 16 65533)) 2 (internScan1 st)

private theorem scan_branch_frame (st : State) (displacement : Word) :
    (execute (.branch .notEqual displacement) 2 st).memory = st.memory ∧
    (execute (.branch .notEqual displacement) 2 st).segments = st.segments ∧
    (execute (.branch .notEqual displacement) 2 st).regs = st.regs ∧
    (execute (.branch .notEqual displacement) 2 st).flags = st.flags := by
  by_cases taken : conditionHolds st.flags .notEqual = true
  · simp [execute,setIp,taken]
  · simp [execute,setIp,taken]

private theorem scan_branch_ip (st : State) (displacement : Word) :
    (execute (.branch .notEqual displacement) 2 st).ip =
      if st.flags.zero then st.ip+2 else st.ip+2+displacement := by
  by_cases flag : st.flags.zero = true
  · simp [execute,conditionHolds,setIp,flag]
  · have falseFlag : st.flags.zero = false := by
      cases actual : st.flags.zero with
      | false => rfl
      | true => exact False.elim (flag actual)
    simp [execute,conditionHolds,setIp,falseFlag]

structure InternScanStepPost (before out : State) : Prop where
  entry : out.ip = if before.memory (physical (before.segments .es) (before.regs .di)) = 0 then 217 else 214
  destination : out.regs .di = before.regs .di+1
  zero : out.flags.zero = true ↔ before.memory (physical (before.segments .es) (before.regs .di)) = 0
  registers : ∀ reg, reg ≠ .di → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- Actual SCASB214/JNE215 advances one byte and either repeats at214 or
exits at217 solely from the concrete byte. Every admitted two-step trace has
the same post and an unchanged BIOS world. Whole NUL-scan termination,
ordered table lookup and Intern/READ remain separate proof obligations. -/
theorem intern_scan_step_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 214) (forward : st.flags.direction = false)
    (zero : readByteReg st .al = 0) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (internScan2 st) ∧
    BiosExecution 2 st (internScan2 st) world world [] ∧
    InternScanStepPost st (internScan2 st) ∧
    (∀ actual, ArchitectureCore.Steps 2 st actual →
      BiosExecution 2 st actual world world [] ∧ InternScanStepPost st actual) := by
  have firstIp : (internScan1 st).ip = 215 := by
    change st.ip+BitVec.ofNat 16 1=215
    rw [entry]
    rfl
  have firstCode : RuntimeCodeLoaded (internScan1 st) := loaded
  have first : FullCore.step st = some (internScan1 st) := FullCore.runtime_string_site loaded .internScan entry
  have second : FullCore.step (internScan1 st) = some (internScan2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .notEqual (BitVec.ofNat 16 65533)))
      (length := 2) firstCode 215 2 firstIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have branch := scan_branch_frame (internScan1 st) (BitVec.ofNat 16 65533)
  have scanZero : (internScan1 st).flags.zero = true ↔
      st.memory (physical (st.segments .es) (st.regs .di)) = 0 := intern_scasb_zero zero
  have target : (internScan2 st).ip =
      if st.memory (physical (st.segments .es) (st.regs .di)) = 0 then 217 else 214 := by
    change (execute (.branch .notEqual (BitVec.ofNat 16 65533)) 2 (internScan1 st)).ip = _
    rw [scan_branch_ip,firstIp]
    by_cases nul : st.memory (physical (st.segments .es) (st.regs .di)) = BitVec.ofNat 8 0
    · have flag := scanZero.mpr nul
      simp [flag,nul]
    · have flag : (internScan1 st).flags.zero = false := by
        cases actual : (internScan1 st).flags.zero with
        | false => rfl
        | true => exact False.elim (nul (scanZero.mp actual))
      simp [flag,nul]
  have post : InternScanStepPost st (internScan2 st) := by
    refine ⟨target,?_,?_,?_,branch.1,branch.2.1,?_,?_,?_⟩
    · unfold internScan2
      rw [congrFun branch.2.2.1 .di]
      simp [internScan1,FullCore.execute,scasbData,stringDelta,forward,setReg,setFlags,setIp]
    · exact (congrArg (fun flags => flags.zero) branch.2.2.2).symm ▸ scanZero
    · intro reg apart
      unfold internScan2
      rw [congrFun branch.2.2.1 reg]
      simp [internScan1,FullCore.execute,scasbData,setReg,setFlags,setIp,apart]
    · exact congrArg (fun flags => flags.direction) branch.2.2.2
    · exact congrArg (fun flags => flags.interrupt) branch.2.2.2
    · exact congrArg (fun flags => flags.trap) branch.2.2.2
  have fullTrace : FullCore.Steps 2 st (internScan2 st) := .succ first (.succ second (.zero _))
  have cpuTrace := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift fullTrace)
  refine ⟨ArchitectureCore.base_steps_lift cpuTrace,bios_execution_base_steps cpuTrace world,post,?_⟩
  intro actual observed
  have same := ArchitectureCore.full_trace_exact fullTrace observed
  rw [same]
  exact ⟨bios_execution_base_steps cpuTrace world,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_scasb_zero
#print axioms SectorLisp.X86.intern_scan_step_execution
