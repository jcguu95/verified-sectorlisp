import SectorLisp.X86.GetTokenSites
import SectorLisp.X86.GetTokenPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def getTokenTerminate (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .terminate) 2 st

/-- Normalize the real memory effective offset before using byte frames. -/
theorem get_token_terminate_memory (st : State) :
    (getTokenTerminate st).memory=storeByte st.memory (physical (st.segments .ds) (st.regs .di)) (readByteReg st .bh) := by
  simp [getTokenTerminate,getTokenSiteInstruction,RuntimeCore.execute,byteMoveData,
    writeByteLocation,readByteLocation,RuntimeCore.readByteSource,effectiveOffset,setMemory,setIp]

structure GetTokenTerminatePost (before out : State) : Prop where
  entry : out.ip=120
  memory : out.memory=storeByte before.memory (physical (before.segments .ds) (before.regs .di)) (readByteReg before .bh)
  written : out.memory (physical (before.segments .ds) (before.regs .di))=readByteReg before .bh
  registers : out.regs=before.regs
  segments : out.segments=before.segments
  flags : out.flags=before.flags

/-- Actual MOV [DI],BH118 writes the real BH byte; it does not advance DI
or change flags/registers. BH0 must be supplied by the real environment/frame
before this instruction establishes a terminating NUL. -/
theorem get_token_terminate_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=118) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (getTokenTerminate st) ∧ BiosExecution 1 st (getTokenTerminate st) world world [] ∧
      GetTokenTerminatePost st (getTokenTerminate st) ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual → actual=getTokenTerminate st ∧
        BiosExecution 1 st actual world world [] ∧ GetTokenTerminatePost st actual) := by
  have runtime : RuntimeCore.Steps 1 st (getTokenTerminate st) :=
    .succ ⟨false,get_token_site_step code .terminate entry false⟩ (.zero _)
  have bios := bios_execution_base_steps runtime world
  have post : GetTokenTerminatePost st (getTokenTerminate st) := by
    refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
    · change st.ip+2=120
      rw [entry]
      rfl
    · simp [getTokenTerminate,getTokenSiteInstruction,RuntimeCore.execute,byteMoveData,
        writeByteLocation,readByteLocation,RuntimeCore.readByteSource,effectiveOffset,setMemory,setIp]
    · simp [getTokenTerminate,getTokenSiteInstruction,RuntimeCore.execute,byteMoveData,
        writeByteLocation,readByteLocation,RuntimeCore.readByteSource,effectiveOffset,setMemory,setIp,storeByte]
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios,post,?_⟩
  intro actual observed
  cases observed with
  | succ first final =>
    obtain ⟨auxiliary,same⟩ := get_token_site_actual code .terminate entry first
    have fixed : RuntimeCore.execute auxiliary (getTokenSiteInstruction .terminate) 2 st=getTokenTerminate st := rfl
    simp only [getTokenSiteLength] at same
    rw [fixed] at same
    cases final
    refine ⟨same,?_,?_⟩
    all_goals rw [same]
    · exact bios
    · exact post

theorem get_token_terminate_byte_frame {st : State} {point : Address}
    (apart : point ≠ physical (st.segments .ds) (st.regs .di)) :
    (getTokenTerminate st).memory point=st.memory point := by
  rw [get_token_terminate_memory]
  simp only [storeByte,if_neg apart]

/-- The true termination store converts the constructed prefix into the
NUL-terminated DS token used by Intern, while preserving every earlier byte. -/
theorem get_token_terminate_token {st : State} {scratch : Nat} {token : List Byte}
    (rep : TokenPrefixRep st scratch token) (destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length))
    (ds : st.segments .ds=0x7c0) (zero : readByteReg st .bh=0) :
    ScratchTokenRep (getTokenTerminate st) scratch token := by
  have bound := rep.bound
  refine ⟨rep.bound,rep.nonzero,?_,?_⟩
  · intro i inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have target : (physical (st.segments .ds) (st.regs .di)).toNat=31744+scratch+token.length := by
      rw [ds,destination,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have apart : physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i)) ≠ physical (st.segments .ds) (st.regs .di) := by
      intro equal
      have numeric := congrArg BitVec.toNat equal
      rw [point,target] at numeric
      omega
    exact (get_token_terminate_byte_frame apart).trans (rep.bytes i inside)
  · change (getTokenTerminate st).memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+token.length)))=0
    rw [get_token_terminate_memory,destination,zero]
    simp [storeByte]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_terminate_execution
#print axioms SectorLisp.X86.get_token_terminate_byte_frame
#print axioms SectorLisp.X86.get_token_terminate_token
#print axioms SectorLisp.X86.get_token_terminate_memory
