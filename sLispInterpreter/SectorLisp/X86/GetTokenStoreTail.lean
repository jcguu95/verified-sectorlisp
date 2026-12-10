import SectorLisp.X86.GetTokenStoreFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def getTokenExchange (st : State) := RuntimeCore.execute false (getTokenSiteInstruction .exchange) 1 (getTokenStore st)
def getTokenStoredKeyboard (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (getTokenSiteInstruction .zero) 2 (getTokenExchange st)

structure GetTokenStoredKeyboardPost (before out : State) : Prop where
  entry : out.ip=98
  function : out.regs .ax=0
  destination : out.regs .di=before.regs .di+1
  savedCharacter : out.regs .si=before.regs .ax
  memory : out.memory=(getTokenStore before).memory
  written : out.memory (physical (before.segments .es) (before.regs .di))=readByteReg before .al
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .di → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- Actual94 STOSB /95 XCHG AX,SI /96 XOR AX,AX reaches INT98.
The byte write, saved original character word, DI advance and AH00 request
are derived from these instructions. Both XOR AF choices retain the full
code/memory/control/nonvolatile frame; no keyboard result is assumed. -/
theorem get_token_store_tail_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=94)
    (forward : st.flags.direction=false) (cs : st.segments .cs=0x7c0) (es : st.segments .es=0x7c0)
    (codeSeparate : 471 ≤ (st.regs .di).toNat) (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 3 st (getTokenStoredKeyboard auxiliary st) ∧
      BiosExecution 3 st (getTokenStoredKeyboard auxiliary st) world world [] ∧
      RuntimeCodeLoaded (getTokenStoredKeyboard auxiliary st) ∧ GetTokenStoredKeyboardPost st (getTokenStoredKeyboard auxiliary st) ∧
      (∀ actual, ArchitectureCore.Steps 3 st actual → ∃ choice, actual=getTokenStoredKeyboard choice st ∧
        BiosExecution 3 st actual world world [] ∧ RuntimeCodeLoaded actual ∧ GetTokenStoredKeyboardPost st actual) := by
  have store := get_token_store_execution code entry forward world
  have storePost := store.2.2.1
  have storeCode := get_token_store_code code cs es codeSeparate
  have exchangeIp : (getTokenExchange st).ip=96 := by
    change (getTokenStore st).ip+1=96
    rw [storePost.entry]
    rfl
  have exchangeCode : RuntimeCodeLoaded (getTokenExchange st) := storeCode
  have post : ∀ choice, GetTokenStoredKeyboardPost st (getTokenStoredKeyboard choice st) := by
    intro choice
    refine ⟨?_,?_,?_,?_,rfl,storePost.written,rfl,?_,?_,?_,?_⟩
    · change (getTokenExchange st).ip+2=98
      rw [exchangeIp]
      rfl
    all_goals simp [getTokenStoredKeyboard,getTokenExchange,getTokenStore,getTokenSiteInstruction,
      RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
      wordXorData,wordLogicFlags,stosbData,stringDelta,forward,setReg,setMemory,setFlags,setIp]
    intro reg notAx notSi notDi
    simp [notAx,notSi,notDi]
  have outCode : ∀ choice, RuntimeCodeLoaded (getTokenStoredKeyboard choice st) := by
    intro choice i inside
    simpa only [(post choice).memory,(post choice).segments,storePost.segments] using storeCode i inside
  have runtime : ∀ choice, RuntimeCore.Steps 3 st (getTokenStoredKeyboard choice st) := by
    intro choice
    exact .succ ⟨false,get_token_site_step code .store entry false⟩
      (.succ ⟨false,get_token_site_step storeCode .exchange storePost.entry false⟩
        (.succ ⟨choice,get_token_site_step exchangeCode .zero exchangeIp choice⟩ (.zero _)))
  refine ⟨ArchitectureCore.base_steps_lift (runtime auxiliary),bios_execution_base_steps (runtime auxiliary) world,
    outCode auxiliary,post auxiliary,?_⟩
  intro actual observed
  cases observed with
  | succ first rest =>
    obtain ⟨firstAux,firstEqual⟩ := get_token_site_actual code .store entry first
    have firstFixed : RuntimeCore.execute firstAux (getTokenSiteInstruction .store) 1 st=getTokenStore st := rfl
    simp only [getTokenSiteLength] at firstEqual
    rw [firstFixed] at firstEqual
    cases firstEqual
    cases rest with
    | succ second last =>
      obtain ⟨secondAux,secondEqual⟩ := get_token_site_actual storeCode .exchange storePost.entry second
      have secondFixed : RuntimeCore.execute secondAux (getTokenSiteInstruction .exchange) 1 (getTokenStore st)=getTokenExchange st := rfl
      simp only [getTokenSiteLength] at secondEqual
      rw [secondFixed] at secondEqual
      cases secondEqual
      cases last with
      | succ third final =>
        obtain ⟨choice,same⟩ := get_token_site_actual exchangeCode .zero exchangeIp third
        simp only [getTokenSiteLength] at same
        cases final
        refine ⟨choice,same,?_,?_,?_⟩
        all_goals rw [same]
        · exact bios_execution_base_steps (runtime choice) world
        · exact outCode choice
        · exact post choice

/-- The actual store plus read-only XCHG/XOR retains the entire allocated
heap, atomic fields and BP cache. CX stays the real frontier throughout. -/
theorem get_token_store_tail_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (es : before.segments .es=0x7c0)
    (scratch : 32768+4*semantic.data.next ≤ (before.regs .di).toNat)
    (post : GetTokenStoredKeyboardPost before out) : EvalMemoryRep semantic out := by
  have stored := get_token_store_eval_memory rep es scratch
  have storeSegments : (getTokenStore before).segments = before.segments := rfl
  refine ⟨?_,?_,(post.registers .bp (by decide) (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (post.registers .cx (by decide) (by decide) (by decide)).trans rep.heap.frontier,
      rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments,storeSegments] using stored.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments,storeSegments] using stored.atomic symbol car cdr defined

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_store_tail_execution
#print axioms SectorLisp.X86.get_token_store_tail_eval_memory
