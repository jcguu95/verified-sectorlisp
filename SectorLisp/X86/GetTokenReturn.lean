import SectorLisp.X86.GetTokenTerminateFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def getTokenRestore (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .restore) 1 (getTokenTerminate st)
def getTokenReturn (st : State) := execute .ret 1 (getTokenRestore st)

structure GetTokenReturnPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (scratch : Nat) (token : List Byte) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  tokenRep : ScratchTokenRep out scratch token
  character : out.regs .ax=before.regs .si
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  destination : out.regs .di=before.regs .di
  memory : out.memory=(getTokenTerminate before).memory
  segments : out.segments=before.segments
  flags : out.flags=before.flags
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .sp → out.regs reg=before.regs reg
  callerWords : ∀ offset : Word, offset.toNat+1<32768 → loadWord out .ss offset=loadWord before .ss offset

/-- Actual118 MOV[DI],BH /120 XCHG AX,SI /121 RET terminates the real
prefix, restores the saved last appended character word and returns via the actual
caller stack. Every admitted trace has the complete token/heap/cache/code/
register/stack post. No successful token, return address or BIOS output is
assumed. GetToken loop and firmware/input reachability remain separate. -/
theorem get_token_return_execution {semantic : AssemblyLisp.EvalState} {st : State} {scratch : Nat} {token : List Byte}
    (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (destination : st.regs .di=BitVec.ofNat 16 (scratch+token.length)) (zero : readByteReg st .bh=0)
    (code : RuntimeCodeLoaded st) (entry : st.ip=118) (cs : st.segments .cs=0x7c0)
    (ss : st.segments .ss=0x7c0) (high : 32768+4*semantic.data.next ≤ (st.regs .di).toNat)
    (stackBound : (st.regs .sp).toNat+1<32768) (world : BiosWorld) :
    ArchitectureCore.Steps 3 st (getTokenReturn st) ∧ BiosExecution 3 st (getTokenReturn st) world world [] ∧
      GetTokenReturnPost semantic st (getTokenReturn st) scratch token ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual → actual=getTokenReturn st ∧
        BiosExecution 3 st actual world world [] ∧ GetTokenReturnPost semantic st actual scratch token) := by
  have terminate := get_token_terminate_execution code entry world
  have termPost := terminate.2.2.1
  have termCode := get_token_terminate_code code cs rep.heap.ds (by omega)
  have restoreIp : (getTokenRestore st).ip=121 := by
    change (getTokenTerminate st).ip+1=121
    rw [termPost.entry]
    rfl
  have restoreCode : RuntimeCodeLoaded (getTokenRestore st) := termCode
  have outCode : RuntimeCodeLoaded (getTokenReturn st) := restoreCode
  have runtime : RuntimeCore.Steps 3 st (getTokenReturn st) :=
    .succ ⟨false,get_token_site_step code .terminate entry false⟩
      (.succ ⟨false,get_token_site_step termCode .restore termPost.entry false⟩
        (.succ ⟨false,get_token_site_step restoreCode .returned restoreIp false⟩ (.zero _)))
  have bios := bios_execution_base_steps runtime world
  have wordFrame : ∀ offset : Word, offset.toNat+1<32768 →
      loadWord (getTokenReturn st) .ss offset=loadWord st .ss offset := by
    intro offset bounded
    have unchanged : loadWord (getTokenReturn st) .ss offset=loadWord (getTokenTerminate st) .ss offset := rfl
    exact unchanged.trans (get_token_terminate_stack_word rep.heap.ds ss (by omega) bounded)
  have oldRep := get_token_terminate_eval_memory rep high
  have tokenRep := get_token_terminate_token prefixRep destination rep.heap.ds zero
  have other : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .sp → (getTokenReturn st).regs reg=st.regs reg := by
    intro reg notAx notSi notSp
    simp [getTokenReturn,getTokenRestore,termPost.registers,getTokenSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,setReg,setIp,notAx,notSi,notSp]
  have outRep : EvalMemoryRep semantic (getTokenReturn st) := by
    refine ⟨?_,?_,(other .bp (by decide) (by decide) (by decide)).trans rep.cache⟩
    · refine ⟨rep.heap.ds,rep.heap.capacity,(other .cx (by decide) (by decide) (by decide)).trans rep.heap.frontier,
        rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr defined
      exact oldRep.heap.encoded address car cdr defined
    · intro symbol car cdr defined
      exact oldRep.atomic symbol car cdr defined
  have outToken : ScratchTokenRep (getTokenReturn st) scratch token :=
    ⟨tokenRep.bound,tokenRep.nonzero,tokenRep.bytes,tokenRep.terminator⟩
  have returned : (getTokenReturn st).ip=loadWord st .ss (st.regs .sp) := by
    change loadWord (getTokenRestore st) .ss ((getTokenRestore st).regs .sp)=_
    have stack : (getTokenRestore st).regs .sp=st.regs .sp := rfl
    rw [stack]
    exact get_token_terminate_stack_word rep.heap.ds ss (by omega) stackBound
  have character : (getTokenReturn st).regs .ax=st.regs .si := by
    simp [getTokenReturn,getTokenRestore,termPost.registers,getTokenSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setReg,setIp]
  have stack : (getTokenReturn st).regs .sp=st.regs .sp+2 := rfl
  have post : GetTokenReturnPost semantic st (getTokenReturn st) scratch token :=
    ⟨outRep,outCode,outToken,character,returned,stack,other .di (by decide) (by decide) (by decide),rfl,rfl,rfl,other,wordFrame⟩
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios,post,?_⟩
  intro actual observed
  have same : actual=getTokenReturn st := by
    cases observed with
    | succ first rest =>
      obtain ⟨firstAux,firstEqual⟩ := get_token_site_actual code .terminate entry first
      have fixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .terminate) 2 st=getTokenTerminate st := rfl
      simp only [getTokenSiteLength] at firstEqual
      rw [fixed] at firstEqual
      cases firstEqual
      cases rest with
      | succ second last =>
        obtain ⟨secondAux,secondEqual⟩ := get_token_site_actual termCode .restore termPost.entry second
        have fixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .restore) 1 (getTokenTerminate st)=getTokenRestore st := rfl
        simp only [getTokenSiteLength] at secondEqual
        rw [fixed] at secondEqual
        cases secondEqual
        cases last with
        | succ third final =>
          obtain ⟨thirdAux,thirdEqual⟩ := get_token_site_actual restoreCode .returned restoreIp third
          have fixed : RuntimeCore.execute thirdAux (getTokenSiteInstruction .returned) 1 (getTokenRestore st)=getTokenReturn st := rfl
          simp only [getTokenSiteLength] at thirdEqual
          rw [fixed] at thirdEqual
          cases final
          exact thirdEqual
  refine ⟨same,?_,?_⟩
  all_goals rw [same]
  · exact bios
  · exact post

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_return_execution
