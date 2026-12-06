import SectorLisp.X86.EvconReturn
import SectorLisp.X86.EvCadrMachine

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem selected_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem selected_sub_add (x y : Word) : x-y+y=x := by
  apply BitVec.eq_of_toNat_eq
  have xb := x.isLt
  have yb := y.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- At402 the chosen current clause is pushed, then the shared EvCadr
sequence reads that real word and the current body fields. -/
def evconSelectedPush (st : State) := execute (.push (.memory ⟨some .di,none,0,.ds⟩)) 2 st
def evconSelectedBody (st : State) := evCadr3 (evconSelectedPush st)

theorem evcon_selected_push_memory (st : State) :
    (evconSelectedPush st).memory = write16 st.memory
      (physical (st.segments .ss) (st.regs .sp-2)) (loadWord st .ds (st.regs .di)) := by
  simp [evconSelectedPush,execute,readOperand,effectiveOffset,storeWord,setMemory,setReg,setIp]

theorem evcon_selected_push_byte_frame {st : State} (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    {address : Address} (outside : address.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat ≤ address.toNat) :
    (evconSelectedPush st).memory address = st.memory address := by
  have offset : (st.regs .sp-2).toNat = (st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 (by omega)
  have point : (physical (st.segments .ss) (st.regs .sp-2)).toNat = 31744+((st.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat,offset]
  rw [evcon_selected_push_memory]
  exact write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-2))
    (lower := 31744+((st.regs .sp).toNat-2)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [point]; omega) (by rw [point]; omega) (by rw [point]; omega) outside

/-- Current heap cells and atomic body fields survive the actual chosen-clause
PUSH. It is the input representation to the real POP/CDR/CAR suffix. -/
theorem evcon_selected_push_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) : EvalMemoryRep semantic (evconSelectedPush st) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  refine ⟨pairlis_push_heap rep.heap layout (.memory ⟨some .di,none,0,.ds⟩) 2,?_,rep.cache⟩
  refine atomic_fields_frame (after := evconSelectedPush st) rep.atomic rep.heap.ds rfl ?_ ?_
  · intro symbol car cdr found distance bounded
    have bound := (rep.atomic symbol car cdr found).1
    have below := atomicBelow symbol car cdr found
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+distance))).toNat = 31744+symbol+distance := by
      rw [rep.heap.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    apply evcon_selected_push_byte_frame ss lower upper
    exact Or.inl (by rw [point]; omega)
  · intro symbol car cdr found
    exact (rep.atomic symbol car cdr found).2.1

theorem evcon_selected_saved_word (st : State) :
    loadWord (evconSelectedPush st) .ss ((evconSelectedPush st).regs .sp) =
      loadWord st .ds (st.regs .di) := by
  have stack : (evconSelectedPush st).regs .sp = st.regs .sp-2 := rfl
  have segments : (evconSelectedPush st).segments = st.segments := rfl
  unfold loadWord
  rw [segments,stack,evcon_selected_push_memory]
  exact write16_at _ _ _

structure EvconSelectedPost (semantic : AssemblyLisp.EvalState) (before out : State)
    (currentClause bodyTail bodyPtr : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 409
  body : out.regs .ax = encodePtr bodyPtr
  bodyBound : PtrInHeap semantic.data.next bodyPtr
  bodyTail : out.regs .di = encodePtr bodyTail
  stack : out.regs .sp = before.regs .sp
  environment : out.regs .dx = before.regs .dx
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  memory : out.memory = write16 before.memory
    (physical (before.segments .ss) (before.regs .sp-2)) (encodePtr currentClause)

/-- Three current semantic fetches supply the chosen clause and body. The
machine still performs all four actual PUSH/POP/CDR/CAR instructions, so the
body pointer is never an assumed machine output. -/
theorem evcon_selected_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    (rep : EvalMemoryRep semantic st)
    (clausesCell : AssemblyLisp.fetch semantic clauses = some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic currentClause = some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic bodyTail = some (body,rest))
    (clausesWord : st.regs .di = encodePtr clauses) (loaded : RuntimeCodeLoaded st) (entry : st.ip = 402)
    (bx : st.regs .bx = 2) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 514 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-2) :
    ArchitectureCore.Steps 4 st (evconSelectedBody st) ∧
    EvconSelectedPost semantic st (evconSelectedBody st) currentClause bodyTail body ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual →
      EvconSelectedPost semantic st actual currentClause bodyTail body) := by
  have layout : StackWordLayout st (st.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have firstCode := push_runtime_loaded loaded layout (.memory ⟨some .di,none,0,.ds⟩) 2
  have firstRep := evcon_selected_push_eval_memory rep cs ss lower upper atomicBelow
  have firstIp : (evconSelectedPush st).ip = 404 := by
    simp [evconSelectedPush,execute,storeWord,setMemory,setReg,setIp,entry]
  have words := assembly_fetch_words rep clausesCell
  have readClause : loadWord st .ds (st.regs .di) = encodePtr currentClause := by
    rw [clausesWord]
    exact words.2.1
  have saved := (evcon_selected_saved_word st).trans readClause
  have suffix := evcadr_execution firstRep firstCode firstIp bx saved tailCell bodyCell
  have first : ArchitectureCore.Steps 1 st (evconSelectedPush st) :=
    .succ (ArchitectureCore.base_step_lift ⟨false,evcon_return_site_step loaded .selected entry false⟩) (.zero _)
  have suffixPost := suffix.2.1
  have post : EvconSelectedPost semantic st (evconSelectedBody st) currentClause bodyTail body := by
    refine ⟨suffixPost.representation,suffixPost.code,suffixPost.entry,suffixPost.expression,
      suffixPost.expressionBound,suffixPost.bodyTail,?_,suffixPost.environment,suffixPost.bx,
      suffixPost.segments,suffixPost.flags,?_⟩
    · unfold evconSelectedBody
      rw [suffixPost.stack]
      change st.regs .sp-2+2 = st.regs .sp
      exact selected_sub_add _ _
    · unfold evconSelectedBody
      rw [suffixPost.memory,evcon_selected_push_memory,readClause]
  refine ⟨selected_append first suffix.1,post,?_⟩
  intro actual observed
  cases observed with
  | succ instruction tail =>
    obtain ⟨auxiliary,equal⟩ := evcon_return_site_cases loaded .selected entry instruction
    have fixed : RuntimeCore.execute auxiliary (evconReturnSiteInstruction .selected) 2 st = evconSelectedPush st := rfl
    have same := equal.trans fixed
    cases same
    have exactSuffix := (evcadr_steps firstCode firstIp).2.2.2.2 actual tail
    rw [exactSuffix]
    exact post

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_selected_push_memory
#print axioms SectorLisp.X86.evcon_selected_push_byte_frame
#print axioms SectorLisp.X86.evcon_selected_push_eval_memory
#print axioms SectorLisp.X86.evcon_selected_saved_word
#print axioms SectorLisp.X86.evcon_selected_execution
