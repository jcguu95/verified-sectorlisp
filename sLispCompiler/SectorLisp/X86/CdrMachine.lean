import SectorLisp.X86.BuiltinMachine
import SectorLisp.X86.CarMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

/-- CDR starts at the second byte of Assoc's CMP immediate. It executes a
real SCASW against ES:DI, advances DI according to DF, then reads DS:DI. -/
def cdr1 (st : State) := FullCore.execute .scasw 1 st
def cdrRun (st : State) := car2 (cdr1 st)

theorem cdr_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 384) :
    ArchitectureCore.Steps 3 st (cdrRun st) ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = cdrRun st) := by
  have firstCode : RuntimeCodeLoaded (cdr1 st) := loaded
  have firstIp : (cdr1 st).ip = 385 := by
    simp [cdr1,FullCore.execute,setIp,entry]
  have first : ArchitectureCore.Step st (cdr1 st) :=
    ArchitectureCore.base_step_lift ⟨false,builtin_site_step loaded .cdrAdvance entry false⟩
  have tail := car_steps firstCode firstIp
  refine ⟨.succ first tail.2.1,?_⟩
  intro actual observed
  cases observed with
  | succ actualFirst actualTail =>
    obtain ⟨auxiliary,same⟩ := builtin_site_cases loaded .cdrAdvance entry actualFirst
    have fixed : RuntimeCore.execute auxiliary (builtinSiteInstruction .cdrAdvance) 1 st = cdr1 st := rfl
    simp only [builtinSiteLength] at same
    rw [fixed] at same
    cases same
    exact tail.2.2 _ actualTail

/-- SCASW preserves the heap, BP cache and atomic byte representation; its ES
comparison changes status flags but requires no assumed ES=DS condition. -/
theorem cdr_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (cdrRun st) := by
  have first : EvalMemoryRep semantic (cdr1 st) := by
    refine ⟨?_,rep.atomic,?_⟩
    · exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,
        rep.heap.domain,rep.heap.children,rep.heap.encoded⟩
    · exact rep.cache
  exact car_eval_memory first

/-- The returned CDR is the actual represented DS word at pointer+2. DF=0
is explicit; arbitrary ES comparison bytes are allowed and do not supply the
result. Every observed three-step trace reads the same original caller word. -/
theorem cdr_execution {semantic : AssemblyLisp.EvalState} {st : State} {pointer car cdr : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr))
    (pointerWord : st.regs .di = encodePtr pointer) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 384) :
    ArchitectureCore.Steps 3 st (cdrRun st) ∧ EvalMemoryRep semantic (cdrRun st) ∧
    (cdrRun st).regs .ax = encodePtr cdr ∧ PtrInHeap semantic.data.next cdr ∧
    (cdrRun st).ip = loadWord st .ss (st.regs .sp) ∧
    (cdrRun st).regs .sp = st.regs .sp+2 ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = cdrRun st) := by
  have words := assembly_fetch_words rep cell
  have frame := car_result (cdr1 st)
  have valueWord : (cdrRun st).regs .ax = encodePtr cdr := by
    unfold cdrRun
    rw [frame.1]
    change loadWord st .ds (st.regs .di+stringDelta st 2) = encodePtr cdr
    simp only [stringDelta,forward,if_false]
    rw [pointerWord]
    exact words.2.2
  have trace := cdr_steps loaded entry
  exact ⟨trace.1,cdr_eval_memory rep,valueWord,words.1.2,frame.2.1,frame.2.2.1,trace.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.cdr_steps
#print axioms SectorLisp.X86.cdr_eval_memory
#print axioms SectorLisp.X86.cdr_execution
