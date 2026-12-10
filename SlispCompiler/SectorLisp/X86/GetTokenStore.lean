import SectorLisp.X86.GetTokenSites

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def getTokenStore (st : State) := FullCore.execute .stosb 1 st

structure GetTokenStorePost (before out : State) : Prop where
  entry : out.ip=95
  destination : out.regs .di=before.regs .di+1
  memory : out.memory=storeByte before.memory (physical (before.segments .es) (before.regs .di)) (readByteReg before .al)
  written : out.memory (physical (before.segments .es) (before.regs .di))=readByteReg before .al
  segments : out.segments=before.segments
  flags : out.flags=before.flags
  registers : ∀ reg, reg ≠ .di → out.regs reg=before.regs reg

/-- Actual STOSB94 writes only the old ES:DI byte and advances DI forward.
The written value is the actual AL, not a chosen token/result oracle. -/
theorem get_token_store_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=94)
    (forward : st.flags.direction=false) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (getTokenStore st) ∧ BiosExecution 1 st (getTokenStore st) world world [] ∧
      GetTokenStorePost st (getTokenStore st) ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual → actual=getTokenStore st ∧
        BiosExecution 1 st actual world world [] ∧ GetTokenStorePost st actual) := by
  have recognized : FullCore.step st=some (getTokenStore st) := by
    apply FullCore.runtime_step_window (instruction := .stosb) (length := 1)
      code 94 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have full : FullCore.Steps 1 st (getTokenStore st) := .succ recognized (.zero _)
  have cpu := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift full)
  have bios := bios_execution_base_steps cpu world
  have post : GetTokenStorePost st (getTokenStore st) := by
    refine ⟨?_,?_,rfl,?_,rfl,rfl,?_⟩
    · change st.ip+1=95
      rw [entry]
      rfl
    · change st.regs .di+stringDelta st 1=st.regs .di+1
      simp [stringDelta,forward]
    · simp [getTokenStore,FullCore.execute,stosbData,setReg,setMemory,setIp,storeByte]
    · intro reg apart
      simp [getTokenStore,FullCore.execute,stosbData,setReg,setMemory,setIp,apart]
  exact ⟨ArchitectureCore.base_steps_lift cpu,bios,post,fun actual observed => by
    have same := ArchitectureCore.full_trace_exact full observed
    refine ⟨same,?_,?_⟩
    all_goals rw [same]
    · exact bios
    · exact post⟩

theorem get_token_store_byte_frame {st : State} {point : Address}
    (apart : point ≠ physical (st.segments .es) (st.regs .di)) :
    (getTokenStore st).memory point=st.memory point := by
  change (storeByte st.memory (physical (st.segments .es) (st.regs .di)) (readByteReg st .al)) point=st.memory point
  simp only [storeByte,if_neg apart]

/-- The actual high scratch write preserves every executable offset0..470,
without freezing mutable token/table lookahead bytes. -/
theorem get_token_store_code {st : State} (code : RuntimeCodeLoaded st)
    (cs : st.segments .cs=0x7c0) (es : st.segments .es=0x7c0) (lower : 471 ≤ (st.regs .di).toNat) :
    RuntimeCodeLoaded (getTokenStore st) := by
  intro i inside
  have codePoint : (physical (st.segments .cs) (BitVec.ofNat 16 i)).toNat=31744+i := by
    rw [cs,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have target : (physical (st.segments .es) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by
    rw [es,physical_boot_toNat]
  have apart : physical (st.segments .cs) (BitVec.ofNat 16 i) ≠ physical (st.segments .es) (st.regs .di) := by
    intro equal
    have numeric := congrArg BitVec.toNat equal
    rw [codePoint,target] at numeric
    omega
  change ((getTokenStore st).memory (physical (st.segments .cs) (BitVec.ofNat 16 i))).toNat=binaryByte i
  rw [get_token_store_byte_frame apart]
  exact code i inside

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_store_execution
#print axioms SectorLisp.X86.get_token_store_byte_frame
#print axioms SectorLisp.X86.get_token_store_code
