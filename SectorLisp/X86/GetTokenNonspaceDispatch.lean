import SectorLisp.X86.GetTokenSpacePrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure GetTokenNonspaceEntryPost (before out : State) : Prop where
  entry : out.ip=94
  character : readByteReg out .al=readByteReg before .dl
  destination : out.regs .di=before.regs .cx
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- Four actual86/88/90/92 instructions derive the untaken space branch
from the real DL byte and reach STOSB94, without any memory write or chosen
flag/token/output. All four instructions ignore the undefined-AF parameter. -/
theorem get_token_nonspace_dispatch_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=86)
    (nonspace : 32<(readByteReg st .dl).toNat) (world : BiosWorld) :
    ArchitectureCore.Steps 4 st (getTokenSkip st) ∧ BiosExecution 4 st (getTokenSkip st) world world [] ∧
      RuntimeCodeLoaded (getTokenSkip st) ∧ GetTokenNonspaceEntryPost st (getTokenSkip st) ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual → actual=getTokenSkip st ∧
        BiosExecution 4 st actual world world [] ∧ GetTokenNonspaceEntryPost st actual) := by
  have firstIp : (getTokenEnter st).ip=88 := by change st.ip+2=88; rw [entry]; rfl
  have secondIp : (getTokenLook st).ip=90 := by change (getTokenEnter st).ip+2=90; rw [firstIp]; rfl
  have thirdIp : (getTokenSpace st).ip=92 := by change (getTokenLook st).ip+2=92; rw [secondIp]; rfl
  have character : readByteReg (getTokenLook st) .al=readByteReg st .dl := by
    change readByteReg (writeByteReg (getTokenEnter st) .al (readByteReg (getTokenEnter st) .dl)) .al=readByteReg st .dl
    rw [readByteReg_write_same]
    rfl
  have below : conditionHolds (getTokenSpace st).flags .belowOrEqual=false := by
    change ((byteAluFlags .cmp (readByteReg (getTokenLook st) .al) (BitVec.ofNat 8 32) (getTokenLook st).flags).carry ||
      (byteAluFlags .cmp (readByteReg (getTokenLook st) .al) (BitVec.ofNat 8 32) (getTokenLook st).flags).zero)=false
    rw [character]
    have bound := (readByteReg st .dl).isLt
    have carry : (byteAluFlags .cmp (readByteReg st .dl) (BitVec.ofNat 8 32) (getTokenLook st).flags).carry=false := by
      have notLess : ¬ (readByteReg st .dl).toNat<32 := by omega
      simpa [byteAluFlags] using show decide ((readByteReg st .dl).toNat<32)=false from by simp [notLess]
    have zero : (byteAluFlags .cmp (readByteReg st .dl) (BitVec.ofNat 8 32) (getTokenLook st).flags).zero=false := by
      change ((readByteReg st .dl-BitVec.ofNat 8 32) == 0)=false
      cases flag : ((readByteReg st .dl-BitVec.ofNat 8 32) == 0) with
      | false => rfl
      | true =>
        have equal : readByteReg st .dl-BitVec.ofNat 8 32=0 := by simpa only [beq_iff_eq] using flag
        have numeric := congrArg BitVec.toNat equal
        simp only [BitVec.toNat_sub,show (BitVec.ofNat 8 32).toNat=32 from by decide,
          show (0 : Byte).toNat=0 from by decide] at numeric
        omega
    rw [carry,zero]
    rfl
  have skipped : getTokenSkip st=setIp (getTokenSpace st) 94 := by
    change execute (.branch .belowOrEqual (BitVec.ofNat 16 2)) 2 (getTokenSpace st)=_
    simp only [execute,below]
    rw [thirdIp]
    simp [setIp]
  have firstCode : RuntimeCodeLoaded (getTokenEnter st) := code
  have secondCode : RuntimeCodeLoaded (getTokenLook st) := firstCode
  have thirdCode : RuntimeCodeLoaded (getTokenSpace st) := secondCode
  have outCode : RuntimeCodeLoaded (getTokenSkip st) := by rw [skipped]; exact thirdCode
  have post : GetTokenNonspaceEntryPost st (getTokenSkip st) := by
    refine ⟨by rw [skipped]; rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [skipped]
      exact character
    all_goals simp [skipped,getTokenSpace,getTokenLook,getTokenEnter,getTokenSiteInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,byteMoveData,
      writeByteLocation,readByteLocation,RuntimeCore.readByteSource,writeByteReg,byteRegWord,byteRegHigh,
      byteAluData,byteAluFlags,byteAluResult,setReg,setFlags,setIp,readOperand,writeOperand]
    intro reg notAx notDi
    simp [notAx,notDi]
  have runtime : RuntimeCore.Steps 4 st (getTokenSkip st) :=
    .succ ⟨false,get_token_site_step code .enter entry false⟩
      (.succ ⟨false,get_token_site_step firstCode .look firstIp false⟩
        (.succ ⟨false,get_token_site_step secondCode .space secondIp false⟩
          (.succ ⟨false,get_token_site_step thirdCode .skip thirdIp false⟩ (.zero _))))
  have bios := bios_execution_base_steps runtime world
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios,outCode,post,?_⟩
  intro actual observed
  have same : actual=getTokenSkip st := by
    cases observed with
    | succ first tail =>
      obtain ⟨firstAux,firstEqual⟩ := get_token_site_actual code .enter entry first
      have fixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .enter) 2 st=getTokenEnter st := rfl
      simp only [getTokenSiteLength] at firstEqual
      rw [fixed] at firstEqual
      cases firstEqual
      cases tail with
      | succ second rest =>
        obtain ⟨secondAux,secondEqual⟩ := get_token_site_actual firstCode .look firstIp second
        have fixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .look) 2 (getTokenEnter st)=getTokenLook st := rfl
        simp only [getTokenSiteLength] at secondEqual
        rw [fixed] at secondEqual
        cases secondEqual
        cases rest with
        | succ third last =>
          obtain ⟨thirdAux,thirdEqual⟩ := get_token_site_actual secondCode .space secondIp third
          have fixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .space) 2 (getTokenLook st)=getTokenSpace st := rfl
          simp only [getTokenSiteLength] at thirdEqual
          rw [fixed] at thirdEqual
          cases thirdEqual
          cases last with
          | succ fourth final =>
            obtain ⟨fourthAux,fourthEqual⟩ := get_token_site_actual thirdCode .skip thirdIp fourth
            have fixed : RuntimeCore.execute fourthAux (getTokenSiteInstruction .skip) 2 (getTokenSpace st)=getTokenSkip st := rfl
            simp only [getTokenSiteLength] at fourthEqual
            rw [fixed] at fourthEqual
            cases final
            exact fourthEqual
  refine ⟨same,?_,?_⟩
  all_goals rw [same]
  · exact bios
  · exact post

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_nonspace_dispatch_execution
