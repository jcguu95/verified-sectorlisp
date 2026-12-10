import SectorLisp.X86.GetTokenSites
import SectorLisp.X86.AssemblyRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def getTokenEnter (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .enter) 2 st
def getTokenLook (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .look) 2 (getTokenEnter st)
def getTokenSpace (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .space) 2 (getTokenLook st)
def getTokenSkip (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .skip) 2 (getTokenSpace st)
def getTokenKeyboardPrefix (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (getTokenSiteInstruction .zero) 2 (getTokenSkip st)

structure GetTokenKeyboardEntryPost (before out : State) : Prop where
  entry : out.ip=98
  function : out.regs .ax=0
  destination : out.regs .di=before.regs .cx
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

private theorem token_space_ips {st : State} (entry : st.ip=86)
    (space : (readByteReg st .dl).toNat ≤ 32) :
    (getTokenEnter st).ip=88 ∧ (getTokenLook st).ip=90 ∧ (getTokenSpace st).ip=92 ∧
      getTokenSkip st=setIp (getTokenSpace st) 96 := by
  have first : (getTokenEnter st).ip=88 := by change st.ip+2=88; rw [entry]; rfl
  have second : (getTokenLook st).ip=90 := by change (getTokenEnter st).ip+2=90; rw [first]; rfl
  have third : (getTokenSpace st).ip=92 := by change (getTokenLook st).ip+2=92; rw [second]; rfl
  have character : readByteReg (getTokenLook st) .al=readByteReg st .dl := by
    change readByteReg (writeByteReg (getTokenEnter st) .al (readByteReg (getTokenEnter st) .dl)) .al=readByteReg st .dl
    rw [readByteReg_write_same]
    rfl
  have below : conditionHolds (getTokenSpace st).flags .belowOrEqual=true := by
    change (byteAluFlags .cmp (readByteReg (getTokenLook st) .al) (BitVec.ofNat 8 32) (getTokenLook st).flags).carry ||
      (byteAluFlags .cmp (readByteReg (getTokenLook st) .al) (BitVec.ofNat 8 32) (getTokenLook st).flags).zero = true
    rw [character]
    by_cases less : (readByteReg st .dl).toNat<32
    · have carry := (byte_cmp_carry (readByteReg st .dl) (BitVec.ofNat 8 32) (getTokenLook st).flags).mpr less
      rw [carry]
      rfl
    · have equal : readByteReg st .dl=BitVec.ofNat 8 32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        omega
      rw [equal]
      simp [byteAluFlags,byteAluResult]
  refine ⟨first,second,third,?_⟩
  change execute (.branch .belowOrEqual (BitVec.ofNat 16 2)) 2 (getTokenSpace st)=_
  simp only [execute,below]
  rw [third]
  simp [setIp]

/-- Actual86→98 whitespace prefix performs five CPU instructions and no
memory writes. AX=0 derives the AH00 keyboard request; both actual XOR AF
choices and the complete nonvolatile/control frame are retained. No key,
firmware return or successful token is an input. -/
theorem get_token_space_prefix_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=86)
    (space : (readByteReg st .dl).toNat ≤ 32) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 5 st (getTokenKeyboardPrefix auxiliary st) ∧
      BiosExecution 5 st (getTokenKeyboardPrefix auxiliary st) world world [] ∧
      RuntimeCodeLoaded (getTokenKeyboardPrefix auxiliary st) ∧
      GetTokenKeyboardEntryPost st (getTokenKeyboardPrefix auxiliary st) ∧
      (∀ actual, ArchitectureCore.Steps 5 st actual → ∃ actualAuxiliary,
        actual=getTokenKeyboardPrefix actualAuxiliary st ∧ BiosExecution 5 st actual world world [] ∧
        RuntimeCodeLoaded actual ∧ GetTokenKeyboardEntryPost st actual) := by
  have ips := token_space_ips entry space
  have firstCode : RuntimeCodeLoaded (getTokenEnter st) := code
  have secondCode : RuntimeCodeLoaded (getTokenLook st) := firstCode
  have thirdCode : RuntimeCodeLoaded (getTokenSpace st) := secondCode
  have fourthCode : RuntimeCodeLoaded (getTokenSkip st) := by rw [ips.2.2.2]; exact thirdCode
  have fourthIp : (getTokenSkip st).ip=96 := by rw [ips.2.2.2]; rfl
  have post : ∀ choice, GetTokenKeyboardEntryPost st (getTokenKeyboardPrefix choice st) := by
    intro choice
    have skipped := ips.2.2.2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change (getTokenSkip st).ip+2=98
      rw [fourthIp]
      rfl
    all_goals simp [getTokenKeyboardPrefix,getTokenSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      skipped,getTokenSpace,getTokenLook,getTokenEnter,SectorLisp.X86.execute,FullCore.execute,
      byteMoveData,writeByteLocation,readByteLocation,RuntimeCore.readByteSource,writeByteReg,byteRegWord,byteRegHigh,
      byteAluData,byteAluFlags,byteAluResult,wordXorData,wordLogicFlags,setReg,setFlags,setIp,readOperand,writeOperand]
    intro reg notAx notDi
    simp [notAx,notDi]
  have outCode : ∀ choice, RuntimeCodeLoaded (getTokenKeyboardPrefix choice st) := by
    intro choice i inside
    simpa only [(post choice).memory,(post choice).segments] using code i inside
  have runtime : ∀ choice, RuntimeCore.Steps 5 st (getTokenKeyboardPrefix choice st) := by
    intro choice
    exact .succ ⟨false,get_token_site_step code .enter entry false⟩
      (.succ ⟨false,get_token_site_step firstCode .look ips.1 false⟩
        (.succ ⟨false,get_token_site_step secondCode .space ips.2.1 false⟩
          (.succ ⟨false,get_token_site_step thirdCode .skip ips.2.2.1 false⟩
            (.succ ⟨choice,get_token_site_step fourthCode .zero fourthIp choice⟩ (.zero _)))))
  refine ⟨ArchitectureCore.base_steps_lift (runtime auxiliary),bios_execution_base_steps (runtime auxiliary) world,
    outCode auxiliary,post auxiliary,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    obtain ⟨firstAux,firstEqual⟩ := get_token_site_actual code .enter entry first
    have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .enter) 2 st=getTokenEnter st := rfl
    simp only [getTokenSiteLength] at firstEqual
    rw [firstFixed] at firstEqual
    cases firstEqual
    cases tail with
    | succ second rest =>
      obtain ⟨secondAux,secondEqual⟩ := get_token_site_actual firstCode .look ips.1 second
      have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .look) 2 (getTokenEnter st)=getTokenLook st := rfl
      simp only [getTokenSiteLength] at secondEqual
      rw [secondFixed] at secondEqual
      cases secondEqual
      cases rest with
      | succ third remaining =>
        obtain ⟨thirdAux,thirdEqual⟩ := get_token_site_actual secondCode .space ips.2.1 third
        have thirdFixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .space) 2 (getTokenLook st)=getTokenSpace st := rfl
        simp only [getTokenSiteLength] at thirdEqual
        rw [thirdFixed] at thirdEqual
        cases thirdEqual
        cases remaining with
        | succ fourth last =>
          obtain ⟨fourthAux,fourthEqual⟩ := get_token_site_actual thirdCode .skip ips.2.2.1 fourth
          have fourthFixed : RuntimeCore.execute fourthAux (getTokenSiteInstruction .skip) 2 (getTokenSpace st)=getTokenSkip st := rfl
          simp only [getTokenSiteLength] at fourthEqual
          rw [fourthFixed] at fourthEqual
          cases fourthEqual
          cases last with
          | succ fifth final =>
            obtain ⟨choice,same⟩ := get_token_site_actual fourthCode .zero fourthIp fifth
            simp only [getTokenSiteLength] at same
            cases final
            refine ⟨choice,same,?_,?_,?_⟩
            all_goals rw [same]
            · exact bios_execution_base_steps (runtime choice) world
            · exact outCode choice
            · exact post choice

/-- The no-write prefix preserves the whole heap/atomic/BP relation while
CX remains its original frontier, before the actual keyboard INT. -/
theorem get_token_keyboard_entry_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : GetTokenKeyboardEntryPost before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(post.registers .bp (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (post.registers .cx (by decide) (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined

/-- The derived entry fetches the real INT16 bytes and its AX=0 supplies
AH00. This is only the architectural request, not a terminating keyboard
service or a verified firmware/IRET implementation. -/
theorem get_token_keyboard_request {before out : State} (code : RuntimeCodeLoaded out)
    (post : GetTokenKeyboardEntryPost before out) :
    ArchitectureCore.decode (fetch out)=some (.interrupt (BitVec.ofNat 8 22),2) ∧
      readByteReg out .ah=0 := by
  have consumed := fetch_runtime_prefix code 98 2 post.entry (by decide) (by decide)
  have certificate : ∀ suffix : List Nat,
      ArchitectureCore.decode ((List.range 2).map (fun i => binaryByte (98+i)) ++ suffix)=
        some (.interrupt (BitVec.ofNat 8 22),2) := by
    intro suffix
    cases suffix <;> rfl
  have decoded := certificate ((fetch out).drop 2)
  rw [← consumed,List.take_append_drop] at decoded
  exact ⟨decoded,by simp [readByteReg,byteRegWord,byteRegHigh,post.function]⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_space_prefix_execution
#print axioms SectorLisp.X86.get_token_keyboard_entry_eval_memory
#print axioms SectorLisp.X86.get_token_keyboard_request
