import SectorLisp.X86.PairlisSecondCons

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- The real loop tail at 363,364,365. POP reads the saved parameter word,
then short JMP returns to the actual TEST at 344. -/
def pairlisTail1 (st : State) := execute (.xchgReg .ax .dx) 1 st
def pairlisTail2 (st : State) := execute (.pop .di) 1 (pairlisTail1 st)
def pairlisTail3 (st : State) :=
  RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 65513)) 2 (pairlisTail2 st)

macro "pairlis_tail_simp" : tactic => `(tactic| simp [pairlisTail1,pairlisTail2,pairlisTail3,
  RuntimeCore.execute,SectorLisp.X86.execute,readOperand,writeOperand,setReg,setIp])

theorem pairlis_tail_result (st : State) :
    (pairlisTail3 st).regs .dx = st.regs .ax ∧
    (pairlisTail3 st).regs .ax = st.regs .dx ∧
    (pairlisTail3 st).regs .di = loadWord st .ss (st.regs .sp) ∧
    (pairlisTail3 st).regs .si = st.regs .si ∧
    (pairlisTail3 st).regs .cx = st.regs .cx ∧
    (pairlisTail3 st).regs .sp = st.regs .sp+2 ∧
    (pairlisTail3 st).regs .bx = st.regs .bx ∧
    (pairlisTail3 st).regs .bp = st.regs .bp ∧
    (pairlisTail3 st).memory = st.memory ∧
    (pairlisTail3 st).segments = st.segments ∧
    (pairlisTail3 st).flags = st.flags := by
  pairlis_tail_simp
  rfl

private theorem pairlis_tail_ips {st : State} (entry : st.ip = 363) :
    (pairlisTail1 st).ip = 364 ∧ (pairlisTail2 st).ip = 365 ∧ (pairlisTail3 st).ip = 344 := by
  pairlis_tail_simp
  rw [entry]
  decide

/-- All three real instructions execute. The return-to-loop target follows
from the short displacement, and the only word read is the real POP operand. -/
theorem pairlis_tail_steps {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 363) : ArchitectureCore.Steps 3 st (pairlisTail3 st) ∧
      (pairlisTail3 st).ip = 344 ∧ RuntimeCodeLoaded (pairlisTail3 st) := by
  have firstCode : RuntimeCodeLoaded (pairlisTail1 st) := loaded
  have secondCode : RuntimeCodeLoaded (pairlisTail2 st) := firstCode
  have result := pairlis_tail_result st
  have finalCode : RuntimeCodeLoaded (pairlisTail3 st) := by
    unfold RuntimeCodeLoaded
    rw [result.2.2.2.2.2.2.2.2.1,result.2.2.2.2.2.2.2.2.2.1]
    exact loaded
  have ips := pairlis_tail_ips entry
  exact ⟨.succ (pairlis_site_architecture_step loaded .newEnvironment entry false)
    (.succ (pairlis_site_architecture_step firstCode .restoreTail ips.1 false)
      (.succ (pairlis_site_architecture_step secondCode .repeat ips.2.1 false) (.zero _))),
    ips.2.2,finalCode⟩

/-- The tail contains no undefined flag-producing instruction. Every actual
architectural execution therefore reads and returns the same saved word and
uses the same new environment, regardless of auxiliary action choices. -/
theorem pairlis_tail_actual {st out : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 363) (actual : ArchitectureCore.Steps 3 st out) : out = pairlisTail3 st := by
  have ips := pairlis_tail_ips entry
  cases actual with
  | succ first tail =>
    obtain ⟨firstAuxiliary,firstEqual⟩ := pairlis_site_cases loaded .newEnvironment entry first
    have firstFixed : RuntimeCore.execute firstAuxiliary (pairlisSiteInstruction .newEnvironment) 1 st =
        pairlisTail1 st := rfl
    have sameFirst := firstEqual.trans firstFixed
    cases sameFirst
    have firstCode : RuntimeCodeLoaded (pairlisTail1 st) := loaded
    cases tail with
    | succ second tail =>
      obtain ⟨secondAuxiliary,secondEqual⟩ :=
        pairlis_site_cases firstCode .restoreTail ips.1 second
      have secondFixed : RuntimeCore.execute secondAuxiliary (pairlisSiteInstruction .restoreTail) 1
          (pairlisTail1 st) = pairlisTail2 st := rfl
      have sameSecond := secondEqual.trans secondFixed
      cases sameSecond
      have secondCode : RuntimeCodeLoaded (pairlisTail2 st) := firstCode
      cases tail with
      | succ third final =>
        obtain ⟨thirdAuxiliary,thirdEqual⟩ := pairlis_site_cases secondCode .repeat ips.2.1 third
        have thirdFixed : RuntimeCore.execute thirdAuxiliary (pairlisSiteInstruction .repeat) 2
            (pairlisTail2 st) = pairlisTail3 st := rfl
        cases final
        exact thirdEqual.trans thirdFixed

/-- The tail preserves evaluator memory and the raw BP cache. The actual
stack word, not a parameter-cdr oracle, supplies DI for the next iteration. -/
theorem pairlis_tail_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (pairlisTail3 st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,
    rep.heap.children,rep.heap.encoded⟩

/-- Exact typed inputs for the next iteration arise from the real result AX,
real saved stack word, and retained SI. None is assumed as a machine output. -/
theorem pairlis_tail_next_inputs {st : State} {environment parameters arguments : Ptr}
    (environmentWord : st.regs .ax = encodePtr environment)
    (savedParameters : loadWord st .ss (st.regs .sp) = encodePtr parameters)
    (argumentsWord : st.regs .si = encodePtr arguments) :
    (pairlisTail3 st).regs .dx = encodePtr environment ∧
    (pairlisTail3 st).regs .di = encodePtr parameters ∧
    (pairlisTail3 st).regs .si = encodePtr arguments := by
  have result := pairlis_tail_result st
  exact ⟨result.1.trans environmentWord,result.2.2.1.trans savedParameters,
    result.2.2.2.1.trans argumentsWord⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_tail_result
#print axioms SectorLisp.X86.pairlis_tail_steps
#print axioms SectorLisp.X86.pairlis_tail_actual
#print axioms SectorLisp.X86.pairlis_tail_eval_memory
#print axioms SectorLisp.X86.pairlis_tail_next_inputs
