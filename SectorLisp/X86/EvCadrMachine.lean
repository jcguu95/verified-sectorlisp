import SectorLisp.X86.PairlisRunBytes

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The shared anonymous-function/COND continuation reads a real saved word,
then its CDR and CAR, and falls through to Eval at 409. -/
inductive EvCadrSite where
  | restore | tail | body
  deriving DecidableEq, Repr

def evCadrSiteOffset : EvCadrSite → Nat
  | .restore => 404 | .tail => 405 | .body => 407

def evCadrSiteLength : EvCadrSite → Nat
  | .restore => 1 | _ => 2

def evCadrSiteInstruction : EvCadrSite → FullCore.Instruction
  | .restore => .core (.pop .di)
  | .tail => .core (.mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩))
  | .body => .core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩))

theorem evcadr_site_certificate (site : EvCadrSite) (suffix : List Nat) :
    FullCore.decode ((List.range (evCadrSiteLength site)).map
      (fun i => binaryByte (evCadrSiteOffset site+i)) ++ suffix) =
      some (evCadrSiteInstruction site,evCadrSiteLength site) := by
  cases site <;> cases suffix <;> rfl

theorem evcadr_site_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvCadrSite)
    (entry : st.ip = BitVec.ofNat 16 (evCadrSiteOffset site)) :
    FullCore.step st = some (FullCore.execute (evCadrSiteInstruction site) (evCadrSiteLength site) st) := by
  apply FullCore.runtime_step_window loaded (evCadrSiteOffset site) (evCadrSiteLength site) entry
    (by cases site <;> decide) (by cases site <;> decide)
  exact evcadr_site_certificate site

def evCadr1 (st : State) := FullCore.execute (evCadrSiteInstruction .restore) 1 st
def evCadr2 (st : State) := FullCore.execute (evCadrSiteInstruction .tail) 2 (evCadr1 st)
def evCadr3 (st : State) := FullCore.execute (evCadrSiteInstruction .body) 2 (evCadr2 st)

macro "evcadr_simp" : tactic => `(tactic| simp [evCadr1,evCadr2,evCadr3,evCadrSiteInstruction,
  FullCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,effectiveOffset,setReg,setIp])

theorem evcadr_result (st : State) :
    (evCadr3 st).regs .di = loadWord st .ds (st.regs .bx+loadWord st .ss (st.regs .sp)) ∧
    (evCadr3 st).regs .ax = loadWord st .ds
      (loadWord st .ds (st.regs .bx+loadWord st .ss (st.regs .sp))) ∧
    (evCadr3 st).regs .sp = st.regs .sp+2 ∧
    (evCadr3 st).regs .dx = st.regs .dx ∧
    (evCadr3 st).regs .si = st.regs .si ∧
    (evCadr3 st).regs .cx = st.regs .cx ∧
    (evCadr3 st).regs .bx = st.regs .bx ∧
    (evCadr3 st).regs .bp = st.regs .bp ∧
    (evCadr3 st).memory = st.memory ∧
    (evCadr3 st).segments = st.segments ∧
    (evCadr3 st).flags = st.flags := by
  evcadr_simp
  constructor <;> rfl

theorem evcadr_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 404) :
    FullCore.Steps 3 st (evCadr3 st) ∧ ArchitectureCore.Steps 3 st (evCadr3 st) ∧
    (evCadr3 st).ip = 409 ∧ RuntimeCodeLoaded (evCadr3 st) ∧
    (∀ out, ArchitectureCore.Steps 3 st out → out = evCadr3 st) := by
  have firstCode : RuntimeCodeLoaded (evCadr1 st) := loaded
  have secondCode : RuntimeCodeLoaded (evCadr2 st) := firstCode
  have finalCode : RuntimeCodeLoaded (evCadr3 st) := secondCode
  have firstIp : (evCadr1 st).ip = 405 := by evcadr_simp; rw [entry]; rfl
  have secondIp : (evCadr2 st).ip = 407 := by evcadr_simp; rw [entry]; rfl
  have finalIp : (evCadr3 st).ip = 409 := by evcadr_simp; rw [entry]; rfl
  have trace : FullCore.Steps 3 st (evCadr3 st) :=
    .succ (evcadr_site_step loaded .restore entry)
      (.succ (evcadr_site_step firstCode .tail firstIp)
        (.succ (evcadr_site_step secondCode .body secondIp) (.zero _)))
  exact ⟨trace,ArchitectureCore.base_steps_lift
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),finalIp,finalCode,
    fun out observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- State-indexed heap representation is rebuilt after the register changes.
Every memory byte, segment, frontier and BP observation is unchanged. -/
theorem evcadr_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (evCadr3 st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,
    rep.heap.children,rep.heap.encoded⟩

structure EvCadrPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (bodyTail body : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 409
  expression : out.regs .ax = encodePtr body
  expressionBound : PtrInHeap semantic.data.next body
  bodyTail : out.regs .di = encodePtr bodyTail
  stack : out.regs .sp = before.regs .sp+2
  environment : out.regs .dx = before.regs .dx
  arguments : out.regs .si = before.regs .si
  bx : out.regs .bx = before.regs .bx
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- Both typed reads are derived from the current evaluator representation.
The POP source is the actual SS:SP word, not a supplied output DI value. -/
theorem evcadr_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {saved ignored bodyTail body rest : Ptr} (rep : EvalMemoryRep semantic st)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 404) (bx : st.regs .bx = 2)
    (savedWord : loadWord st .ss (st.regs .sp) = encodePtr saved)
    (tailCell : AssemblyLisp.fetch semantic saved = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic bodyTail = some (body,rest)) :
    ArchitectureCore.Steps 3 st (evCadr3 st) ∧ EvCadrPost semantic st (evCadr3 st) bodyTail body ∧
    (∀ out, ArchitectureCore.Steps 3 st out → EvCadrPost semantic st out bodyTail body) := by
  have tailWords := assembly_fetch_words rep tailCell
  have bodyWords := assembly_fetch_words rep bodyCell
  have readTail : loadWord st .ds (st.regs .bx+loadWord st .ss (st.regs .sp)) = encodePtr bodyTail := by
    rw [bx,savedWord,BitVec.add_comm]
    exact tailWords.2.2
  have readBody : loadWord st .ds
      (loadWord st .ds (st.regs .bx+loadWord st .ss (st.regs .sp))) = encodePtr body := by
    rw [readTail]
    exact bodyWords.2.1
  have result := evcadr_result st
  have trace := evcadr_steps loaded entry
  have post : EvCadrPost semantic st (evCadr3 st) bodyTail body :=
    ⟨evcadr_eval_memory rep,trace.2.2.2.1,trace.2.2.1,result.2.1.trans readBody,bodyWords.1.1,
      result.1.trans readTail,result.2.2.1,result.2.2.2.1,result.2.2.2.2.1,
      result.2.2.2.2.2.2.1,result.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.1,result.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨trace.2.1,post,?_⟩
  intro out observed
  rw [trace.2.2.2.2 out observed]
  exact post

/-- Composition with a derived Pairlis post reads the original saved caller
word. This helper does not by itself assert that a Pairlis run exists. -/
theorem pairlis_post_evcadr {semantic : AssemblyLisp.EvalState} {before middle : State}
    {data : Lisp.State} {result saved ignored bodyTail body rest : Ptr}
    (post : PairlisRunPost semantic before middle data result)
    (bx : before.regs .bx = 2) (upper : (before.regs .sp).toNat+1 < 32768)
    (savedWord : loadWord before .ss (before.regs .sp) = encodePtr saved)
    (tailCell : AssemblyLisp.fetch (pairlisFinalState semantic data) saved = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch (pairlisFinalState semantic data) bodyTail = some (body,rest)) :
    ArchitectureCore.Steps 3 middle (evCadr3 middle) ∧
      EvCadrPost (pairlisFinalState semantic data) middle (evCadr3 middle) bodyTail body ∧
      (∀ out, ArchitectureCore.Steps 3 middle out →
        EvCadrPost (pairlisFinalState semantic data) middle out bodyTail body) := by
  have saved : loadWord middle .ss (middle.regs .sp) = encodePtr saved := by
    rw [post.stack]
    exact (post.callerWords (before.regs .sp) (Nat.le_refl _) upper).trans savedWord
  exact evcadr_execution post.representation post.code post.continuation (post.bx.trans bx)
    saved tailCell bodyCell

end SectorLisp.X86

#print axioms SectorLisp.X86.evcadr_site_certificate
#print axioms SectorLisp.X86.evcadr_site_step
#print axioms SectorLisp.X86.evcadr_result
#print axioms SectorLisp.X86.evcadr_steps
#print axioms SectorLisp.X86.evcadr_eval_memory
#print axioms SectorLisp.X86.evcadr_execution
#print axioms SectorLisp.X86.pairlis_post_evcadr
