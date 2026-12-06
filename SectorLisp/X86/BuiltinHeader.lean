import SectorLisp.X86.BuiltinMachine
import SectorLisp.X86.EvalApplicationDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def builtinHeader1 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .limit) 3 st
def builtinHeader2 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .resolve) 2 (builtinHeader1 st)
def builtinHeader3 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .first) 2 (builtinHeader2 st)
def builtinHeader4 (st : State) := RuntimeCore.execute false (builtinSiteInstruction .atomBranch) 2 (builtinHeader3 st)

structure BuiltinHeaderFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .di → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

private theorem header_ip_frame (st : State) (target : Word) : BuiltinHeaderFrame st (setIp st target) :=
  ⟨rfl,rfl,by intro reg apart; rfl,rfl,rfl,rfl⟩

private theorem header_compare_frame (st : State) (left right : Word) (target : Word) :
    BuiltinHeaderFrame st (setIp (setFlags st (aluFlags .cmp left right st.flags)) target) :=
  ⟨rfl,rfl,by intro reg apart; rfl,rfl,rfl,rfl⟩

private theorem header_branch_frame (st : State) (condition : Condition) (offset : Word) (length : Nat) :
    BuiltinHeaderFrame st (execute (.branch condition offset) length st) := by
  simp only [execute]
  split <;> exact header_ip_frame st _

private theorem header_di_frame (st : State) (value target : Word) :
    BuiltinHeaderFrame st (setReg (setIp st target) .di value) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apart
  simp [setReg,setIp,apart]

/-- The unconditional first-argument read changes DI only; neither CMP nor
branches restore old status flags. DF/IF/TF and all caller bytes survive. -/
theorem builtin_header_frame (st : State) : BuiltinHeaderFrame st (builtinHeader4 st) := by
  have first : BuiltinHeaderFrame st (builtinHeader1 st) := header_compare_frame st _ _ _
  have second : BuiltinHeaderFrame (builtinHeader1 st) (builtinHeader2 st) := header_branch_frame _ _ _ _
  have third : BuiltinHeaderFrame (builtinHeader2 st) (builtinHeader3 st) := header_di_frame _ _ _
  have last : BuiltinHeaderFrame (builtinHeader3 st) (builtinHeader4 st) := header_branch_frame _ _ _ _
  exact ⟨last.memory.trans (third.memory.trans (second.memory.trans first.memory)),
    last.segments.trans (third.segments.trans (second.segments.trans first.segments)),
    by intro reg apart; exact (last.registers reg apart).trans ((third.registers reg apart).trans
      ((second.registers reg apart).trans (first.registers reg apart))),
    last.direction.trans (third.direction.trans (second.direction.trans first.direction)),
    last.interrupt.trans (third.interrupt.trans (second.interrupt.trans first.interrupt)),
    last.trap.trans (third.trap.trans (second.trap.trans first.trap))⟩

private theorem builtin_header_code {before out : State} (code : RuntimeCodeLoaded before)
    (memory : out.memory = before.memory) (segments : out.segments = before.segments) : RuntimeCodeLoaded out := by
  intro i bounded
  simpa [memory,segments] using code i bounded

/-- For every bounded low symbol, actual CMP AX,50 supplies the JA and JE
facts. Noncanonical symbol tags retain their real low-interval behavior. -/
theorem builtin_header_ips {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol ≤ 50) (entry : st.ip = 251) :
    (builtinHeader1 st).ip = 254 ∧ (builtinHeader2 st).ip = 256 ∧
    (builtinHeader3 st).ip = 258 ∧
    (builtinHeader4 st).ip = (if symbol=50 then 367 else 260) := by
  have symbolBound : symbol < 65536 := by omega
  have carry : (builtinHeader1 st).flags.carry = decide (symbol<50) := by
    change decide ((st.regs .ax).toNat < (BitVec.ofNat 16 50).toNat) = _
    rw [word]
    simp only [encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound]
  have zero : (builtinHeader1 st).flags.zero = decide (symbol=50) := by
    change ((st.regs .ax-BitVec.ofNat 16 50) == 0) = _
    by_cases equal : symbol=50
    · subst symbol
      simp [word,encodePtr]
    · have different : st.regs .ax ≠ BitVec.ofNat 16 50 := by
        intro same
        have number := congrArg BitVec.toNat same
        rw [word] at number
        simp only [encodePtr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt symbolBound] at number
        exact equal number
      rw [eval_subtract_beq_zero_false different]
      simp only [equal,decide_false]
  have above : conditionHolds (builtinHeader1 st).flags .above = false := by
    simp only [conditionHolds,carry,zero]
    by_cases less : symbol<50
    · simp [less]
    · have equal : symbol=50 := by omega
      simp [equal]
  have firstIp : (builtinHeader1 st).ip = 254 := by
    simp [builtinHeader1,builtinSiteInstruction,RuntimeCore.execute,setIp,entry]
  have secondIp : (builtinHeader2 st).ip = 256 := by
    unfold builtinHeader2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,above]
    rw [firstIp]
    simp [setIp]
  have thirdIp : (builtinHeader3 st).ip = 258 := by
    simp only [builtinHeader3,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,writeOperand,setReg,setIp]
    rw [secondIp]
    decide
  have thirdZero : (builtinHeader3 st).flags.zero = decide (symbol=50) := by
    unfold builtinHeader3 builtinHeader2
    simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,above]
    exact zero
  refine ⟨firstIp,secondIp,thirdIp,?_⟩
  unfold builtinHeader4
  simp only [builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,conditionHolds,thirdZero]
  rw [thirdIp]
  by_cases equal : symbol=50 <;> simp [equal,setIp] <;> decide

private theorem builtin_header_site_exact {st out : State} (code : RuntimeCodeLoaded st) (site : BuiltinSite)
    (entry : st.ip = BitVec.ofNat 16 (builtinSiteOffset site))
    (notEqual : site ≠ .equalTest) (notAtom : site ≠ .atomTest) (notFalse : site ≠ .falseValue)
    (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) st := by
  obtain ⟨auxiliary,same⟩ := builtin_site_cases code site entry actual
  exact same.trans (builtin_site_action_fixed site auxiliary st notEqual notAtom notFalse)

/-- Every actual four-step low-builtin prefix executes CMP/JA/MOV/JE and
reaches the same output, independently of the permitted auxiliary choices. -/
theorem builtin_header_steps {st : State} {symbol : Nat}
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol ≤ 50)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 4 st (builtinHeader4 st) ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = builtinHeader4 st) := by
  have ips := builtin_header_ips word bounded entry
  have frame1 := builtin_site_memory_frame .limit false st
  have code1 : RuntimeCodeLoaded (builtinHeader1 st) := builtin_header_code code frame1.1 frame1.2
  have frame2 := builtin_site_memory_frame .resolve false (builtinHeader1 st)
  have code2 : RuntimeCodeLoaded (builtinHeader2 st) := builtin_header_code code1 frame2.1 frame2.2
  have frame3 := builtin_site_memory_frame .first false (builtinHeader2 st)
  have code3 : RuntimeCodeLoaded (builtinHeader3 st) := builtin_header_code code2 frame3.1 frame3.2
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : BuiltinSite,
      before.ip = BitVec.ofNat 16 (builtinSiteOffset site) → ArchitectureCore.Step before
        (RuntimeCore.execute false (builtinSiteInstruction site) (builtinSiteLength site) before) := by
    intro before loaded site ip
    exact ArchitectureCore.base_step_lift ⟨false,builtin_site_step loaded site ip false⟩
  refine ⟨.succ (lift code .limit entry) (.succ (lift code1 .resolve ips.1)
    (.succ (lift code2 .first ips.2.1) (.succ (lift code3 .atomBranch ips.2.2.1) (.zero _)))),?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    have same := builtin_header_site_exact code .limit entry (by decide) (by decide) (by decide) first
    cases same
    cases tail with
    | succ second tail =>
      have same := builtin_header_site_exact code1 .resolve ips.1 (by decide) (by decide) (by decide) second
      cases same
      cases tail with
      | succ third tail =>
        have same := builtin_header_site_exact code2 .first ips.2.1 (by decide) (by decide) (by decide) third
        cases same
        cases tail with
        | succ fourth final =>
          cases final
          exact builtin_header_site_exact code3 .atomBranch ips.2.2.1 (by decide) (by decide) (by decide) fourth

/-- The unconditionally loaded first parameter comes from the actual current
heap-aware fetch, even for READ/PRINT/NIL markers. No CAR(NIL)=NIL convention
is added to the machine. -/
theorem builtin_header_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments first rest : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic arguments = some (first,rest))
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol ≤ 50)
    (argumentWord : st.regs .si = encodePtr arguments) (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 4 st (builtinHeader4 st) ∧ EvalMemoryRep semantic (builtinHeader4 st) ∧
    RuntimeCodeLoaded (builtinHeader4 st) ∧
    (builtinHeader4 st).ip = (if symbol=50 then 367 else 260) ∧
    (builtinHeader4 st).regs .di = encodePtr first ∧ PtrInHeap semantic.data.next first ∧
    BuiltinHeaderFrame st (builtinHeader4 st) ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = builtinHeader4 st) := by
  have frame := builtin_header_frame st
  have outputRep : EvalMemoryRep semantic (builtinHeader4 st) := by
    refine ⟨?_,?_,(frame.registers .bp (by decide)).trans rep.cache⟩
    · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
        (frame.registers .cx (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr found
      simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr found
    · intro symbol car cdr found
      have fields := rep.atomic symbol car cdr found
      simpa [MachineCell,loadWord,frame.memory,frame.segments] using fields
  have words := assembly_fetch_words rep cell
  have valueWord : (builtinHeader4 st).regs .di = encodePtr first := by
    have loaded : (builtinHeader4 st).regs .di = loadWord st .ds (st.regs .si) := by
      have branchRegisters (source : State) (condition : Condition) (offset : Word) (length : Nat) :
          (execute (.branch condition offset) length source).regs = source.regs := by
        simp only [execute]
        split <;> rfl
      have regs2 : (builtinHeader2 st).regs = st.regs := branchRegisters _ _ _ _
      have memory2 : (builtinHeader2 st).memory = st.memory :=
        (builtin_site_memory_frame .resolve false (builtinHeader1 st)).1
      have segments2 : (builtinHeader2 st).segments = st.segments :=
        (builtin_site_memory_frame .resolve false (builtinHeader1 st)).2
      have regs4 : (builtinHeader4 st).regs = (builtinHeader3 st).regs := branchRegisters _ _ _ _
      rw [regs4]
      simp only [builtinHeader3,builtinSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute,writeOperand,readOperand,effectiveOffset,setReg,setIp]
      simp [loadWord,regs2,memory2,segments2,builtinHeader1,RuntimeCore.execute,builtinSiteInstruction,setIp,setFlags]
    rw [loaded,argumentWord]
    exact words.2.1
  have trace := builtin_header_steps word bounded code entry
  exact ⟨trace.1,outputRep,builtin_header_code code frame.memory frame.segments,
    (builtin_header_ips word bounded entry).2.2.2,valueWord,words.1.1,frame,trace.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_header_frame
#print axioms SectorLisp.X86.builtin_header_ips
#print axioms SectorLisp.X86.builtin_header_steps
#print axioms SectorLisp.X86.builtin_header_execution
