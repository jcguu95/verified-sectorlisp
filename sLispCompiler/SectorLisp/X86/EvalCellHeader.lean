import SectorLisp.X86.EvalCellDispatch
import SectorLisp.X86.AssemblyRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive EvalCellSite where
  | expression | operator | quoteCompare | arguments | quoteBranch | condCompare | condBranch
  deriving DecidableEq, Repr

def evalCellSiteOffset : EvalCellSite → Nat
  | .expression => 415 | .operator => 416 | .quoteCompare => 417 | .arguments => 420
  | .quoteBranch => 422 | .condCompare => 424 | .condBranch => 427

def evalCellSiteLength : EvalCellSite → Nat
  | .expression | .operator => 1
  | .quoteCompare | .condCompare => 3
  | _ => 2

def evalCellSiteInstruction : EvalCellSite → RuntimeCore.Instruction
  | .expression => .base (.base (.core (.xchgReg .ax .si)))
  | .operator => .base (.base .lodsw)
  | .quoteCompare => .compareWordImmediate .ax (BitVec.ofNat 16 12)
  | .arguments => .base (.base (.core (.mov (.reg .di) (.memory ⟨some .si,none,0,.ds⟩))))
  | .quoteBranch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 65497))))
  | .condCompare => .compareWordImmediate .ax (BitVec.ofNat 16 18)
  | .condBranch => .base (.base (.core (.branch .equal (BitVec.ofNat 16 65497))))

/-- The consumed prefixes include both immediate-word CMPs and both backward
JEs. They are certified from the actual image, independently of fetch suffixes. -/
theorem eval_cell_site_certificate (site : EvalCellSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (evalCellSiteLength site)).map
      (fun i => binaryByte (evalCellSiteOffset site+i)) ++ suffix) =
      some (evalCellSiteInstruction site,evalCellSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem eval_cell_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvalCellSite)
    (entry : st.ip = BitVec.ofNat 16 (evalCellSiteOffset site)) (auxiliary : Bool) :
    RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (evalCellSiteInstruction site) (evalCellSiteLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (evalCellSiteOffset site) (evalCellSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact eval_cell_site_certificate site

/-- None of these instructions produces undefined flags. The architectural
auxiliary action therefore has no effect at these seven fixed sites. -/
theorem eval_cell_site_action_fixed (site : EvalCellSite) (auxiliary : Bool) (st : State) :
    RuntimeCore.execute auxiliary (evalCellSiteInstruction site) (evalCellSiteLength site) st =
      RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) st := by
  cases site <;> rfl

theorem eval_cell_site_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : EvalCellSite)
    (entry : st.ip = BitVec.ofNat 16 (evalCellSiteOffset site)) (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) st := by
  have consumed := fetch_runtime_prefix loaded (evalCellSiteOffset site) (evalCellSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  have window := eval_cell_site_certificate site ((fetch st).drop (evalCellSiteLength site))
  rw [← consumed,List.take_append_drop] at window
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict window actual
  exact (Option.some.inj (transition.symm.trans (eval_cell_site_step loaded site entry auxiliary))).trans
    (eval_cell_site_action_fixed site auxiliary st)

def evalCell1 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .expression) 1 st
def evalCell2 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .operator) 1 (evalCell1 st)
def evalCell3 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .quoteCompare) 3 (evalCell2 st)
def evalCell4 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .arguments) 2 (evalCell3 st)

macro "eval_cell_simp" : tactic => `(tactic| simp [evalCell1,evalCell2,evalCell3,evalCell4,evalCellSiteInstruction,
  RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,lodswData,
  readOperand,writeOperand,effectiveOffset,setReg,setIp,setFlags])

structure EvalCellFrame (before after : State) : Prop where
  memory : after.memory = before.memory
  segments : after.segments = before.segments
  registers : ∀ reg, reg ≠ .ax → reg ≠ .si → reg ≠ .di → after.regs reg = before.regs reg
  direction : after.flags.direction = before.flags.direction
  interrupt : after.flags.interrupt = before.flags.interrupt
  trap : after.flags.trap = before.flags.trap

theorem eval_cell_header_frame (st : State) : EvalCellFrame st (evalCell4 st) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  intro reg apartAx apartSi apartDi
  cases reg <;> simp_all [evalCell1,evalCell2,evalCell3,evalCell4,evalCellSiteInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,lodswData,
    readOperand,writeOperand,effectiveOffset,setReg,setIp,setFlags]

/-- Both actual reads use the original expression address. DF controls only
LODSW's increment; forward execution selects the real expression CDR slot. -/
theorem eval_cell_header_reads {st : State} (forward : st.flags.direction = false) :
    (evalCell4 st).regs .ax = loadWord st .ds (st.regs .ax) ∧
    (evalCell4 st).regs .si = st.regs .ax+2 ∧
    (evalCell4 st).regs .di = loadWord st .ds (st.regs .ax+2) := by
  eval_cell_simp
  simp [stringDelta,forward]
  constructor <;> rfl

private theorem eval_cell_header_ips {st : State} (entry : st.ip = 415) :
    (evalCell1 st).ip = 416 ∧ (evalCell2 st).ip = 417 ∧
    (evalCell3 st).ip = 420 ∧ (evalCell4 st).ip = 422 := by
  eval_cell_simp
  rw [entry]
  decide

/-- All four header instructions execute from the retained loaded bytes;
the new immediate CMP is covered by RuntimeCore, not by a surrogate Core rule. -/
theorem eval_cell_header_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 415) :
    ArchitectureCore.Steps 4 st (evalCell4 st) ∧ (evalCell4 st).ip = 422 ∧
    RuntimeCodeLoaded (evalCell4 st) := by
  have firstCode : RuntimeCodeLoaded (evalCell1 st) := loaded
  have secondCode : RuntimeCodeLoaded (evalCell2 st) := firstCode
  have thirdCode : RuntimeCodeLoaded (evalCell3 st) := secondCode
  have finalCode : RuntimeCodeLoaded (evalCell4 st) := thirdCode
  have ips := eval_cell_header_ips entry
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : EvalCellSite,
      before.ip = BitVec.ofNat 16 (evalCellSiteOffset site) → ArchitectureCore.Step before
        (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before) := by
    intro before code site ip
    exact ArchitectureCore.base_step_lift ⟨false,eval_cell_site_step code site ip false⟩
  exact ⟨.succ (lift loaded .expression entry)
    (.succ (lift firstCode .operator ips.1)
      (.succ (lift secondCode .quoteCompare ips.2.1)
        (.succ (lift thirdCode .arguments ips.2.2.1) (.zero _)))),ips.2.2.2,finalCode⟩

theorem eval_cell_header_actual {st out : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 415)
    (actual : ArchitectureCore.Steps 4 st out) : out = evalCell4 st := by
  have ips := eval_cell_header_ips entry
  cases actual with
  | succ first tail =>
    have sameFirst := eval_cell_site_exact loaded .expression entry first
    cases sameFirst
    have firstCode : RuntimeCodeLoaded (evalCell1 st) := loaded
    cases tail with
    | succ second tail =>
      have sameSecond := eval_cell_site_exact firstCode .operator ips.1 second
      cases sameSecond
      have secondCode : RuntimeCodeLoaded (evalCell2 st) := firstCode
      cases tail with
      | succ third tail =>
        have sameThird := eval_cell_site_exact secondCode .quoteCompare ips.2.1 third
        cases sameThird
        have thirdCode : RuntimeCodeLoaded (evalCell3 st) := secondCode
        cases tail with
        | succ fourth final =>
          cases final
          exact eval_cell_site_exact thirdCode .arguments ips.2.2.1 fourth

/-- Representation is reconstructed at the changed register state while all
physical heap/atomic bytes, CX frontier and cached BP are retained. -/
theorem eval_cell_header_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (evalCell4 st) := by
  have frame := eval_cell_header_frame st
  refine ⟨?_,?_,(frame.registers .bp (by decide) (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun frame.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (frame.registers .cx (by decide) (by decide) (by decide)).trans rep.heap.frontier,
      rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr cell
    simpa [MachineCell,loadWord,frame.memory,frame.segments] using rep.heap.encoded address car cdr cell
  · intro symbol car cdr defined
    simpa [AtomicFieldsRep,MachineCell,loadWord,frame.memory,frame.segments] using rep.atomic symbol car cdr defined

structure EvalCellHeaderPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (function arguments : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 422
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  argumentWord : out.regs .di = encodePtr arguments
  argumentBound : PtrInHeap semantic.data.next arguments
  frame : EvalCellFrame before out

/-- Source semantic fetch supplies the typed operator and argument identities;
the machine obtains both from its actual LODSW and MOV reads. -/
theorem eval_cell_header_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {function arguments : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (function,arguments))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 415) :
    ArchitectureCore.Steps 4 st (evalCell4 st) ∧ EvalCellHeaderPost semantic st (evalCell4 st) function arguments ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → EvalCellHeaderPost semantic st actual function arguments) := by
  have words := assembly_fetch_words rep cell
  have reads := eval_cell_header_reads forward
  have trace := eval_cell_header_steps loaded entry
  have functionWord : (evalCell4 st).regs .ax = encodePtr function := by
    rw [reads.1,expressionWord]
    exact words.2.1
  have argumentWord : (evalCell4 st).regs .di = encodePtr arguments := by
    rw [reads.2.2,expressionWord]
    exact words.2.2
  have post : EvalCellHeaderPost semantic st (evalCell4 st) function arguments :=
    ⟨eval_cell_header_eval_memory rep,trace.2.2,trace.2.1,functionWord,words.1.1,
      argumentWord,words.1.2,eval_cell_header_frame st⟩
  refine ⟨trace.1,post,?_⟩
  intro actual observed
  rw [eval_cell_header_actual loaded entry observed]
  exact post

/-- QUOTE's branch condition is the defined zero flag of the real CMPAX12,
which survives the intervening MOV of the argument pointer. -/
theorem eval_cell_quote_zero {st : State}
    (operatorWord : loadWord st .ds (st.regs .ax) = BitVec.ofNat 16 12) :
    (evalCell4 st).flags.zero = true := by
  change ((loadWord st .ds (st.regs .ax)-BitVec.ofNat 16 12) == 0) = true
  rw [operatorWord]
  decide

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cell_site_certificate
#print axioms SectorLisp.X86.eval_cell_site_step
#print axioms SectorLisp.X86.eval_cell_site_action_fixed
#print axioms SectorLisp.X86.eval_cell_site_exact
#print axioms SectorLisp.X86.eval_cell_header_frame
#print axioms SectorLisp.X86.eval_cell_header_reads
#print axioms SectorLisp.X86.eval_cell_header_steps
#print axioms SectorLisp.X86.eval_cell_header_actual
#print axioms SectorLisp.X86.eval_cell_header_eval_memory
#print axioms SectorLisp.X86.eval_cell_header_execution
#print axioms SectorLisp.X86.eval_cell_quote_zero
