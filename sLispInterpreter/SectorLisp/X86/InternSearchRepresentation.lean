import SectorLisp.X86.InternPreparationRep
import SectorLisp.X86.InternSearchFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The initial XOR AF may differ between two admitted preparations. They
still share exactly the loop inputs needed by the strengthened search induction,
including the newly computed BP count and decremented SP. -/
theorem intern_prepared_search_frame {before first second : State}
    (left : InternPreparationPost before first) (right : InternPreparationPost before second) :
    InternSearchFrame first second := by
  refine ⟨right.memory.trans left.memory.symm,right.segments.trans left.segments.symm,?_,
    right.direction.trans left.direction.symm,right.interrupt.trans left.interrupt.symm,
    right.trap.trans left.trap.symm⟩
  intro reg notDi notAx notSi notCx
  by_cases bp : reg=.bp
  · subst reg
    exact right.countWord.trans left.countWord.symm
  · exact (right.registers reg bp notDi).trans (left.registers reg bp notDi).symm

/-- Matching returns restore CX from the real saved scratch word. When this
word is the original frontier, the full heap/atomic/BP-cache representation
is recovered. No unchanged-CX assertion is made for the comparison loop. -/
theorem intern_matched_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    {scratch symbol : Nat} (rep : EvalMemoryRep semantic before)
    (scratchWord : before.regs .cx = BitVec.ofNat 16 scratch)
    (post : InternCandidateMatchedPost before out scratch symbol) : EvalMemoryRep semantic out := by
  have restored : out.regs .cx = before.regs .cx := post.restored.trans scratchWord.symm
  refine ⟨?_,?_,(post.registers .bp (by decide) (by decide) (by decide) (by decide) (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      restored.trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr found
    simpa [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr found
  · intro offset car cdr found
    simpa [MachineCell,loadWord,post.memory,post.segments] using rep.atomic offset car cdr found

/-- Existing semantic first-name lookup returns a member with that spelling,
including when later records have duplicate names. It is not an arbitrary
matching offset selected from the table. -/
theorem first_initial_name_member {token : List Byte} {records : List (Nat × List Byte)} {result : Nat}
    (found : firstInitialName token records = some result) : (result,token) ∈ records := by
  revert found
  induction records with
  | nil =>
    intro found
    simp [firstInitialName] at found
  | cons head rest ih =>
    intro found
    rcases head with ⟨offset,name⟩
    by_cases equal : name=token
    · have chosen : offset=result := by simpa only [firstInitialName,if_pos equal,Option.some.injEq] using found
      simp [chosen,equal]
    · have later : firstInitialName token rest = some result := by
        simpa only [firstInitialName,if_neg equal] using found
      exact List.mem_cons_of_mem _ (ih later)

/-- Actual first-match offsets remain representable atom pointers; this bound
comes from the RAM symbol representation, rather than a successful AX oracle. -/
theorem intern_first_match_bound {before : State} {start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep before start records finish)
    (found : firstInitialName token records = some result) : result < 32768 := by
  have represented := (scan.names result token (first_initial_name_member found)).1
  have bound := represented.bound
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_prepared_search_frame
#print axioms SectorLisp.X86.intern_matched_eval_memory
#print axioms SectorLisp.X86.first_initial_name_member
#print axioms SectorLisp.X86.intern_first_match_bound
