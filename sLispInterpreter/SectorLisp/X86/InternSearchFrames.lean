import SectorLisp.X86.InternCandidate
import SectorLisp.X86.InternCandidateRejectFixed
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Intern197 reloads AX/CX/SI and advances DI. Its remaining input words,
all memory/segments and DF/IF/TF survive rejected candidates. Status flags
are deliberately unrestricted; CX is not a heap-frontier register in-loop. -/
structure InternSearchFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .di → reg ≠ .ax → reg ≠ .si → reg ≠ .cx → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

theorem intern_search_frame_refl (st : State) : InternSearchFrame st st :=
  ⟨rfl,rfl,by intro reg notDi notAx notSi notCx; rfl,rfl,rfl,rfl⟩

theorem intern_search_skip_frame {before middle out : State} {next : Nat}
    (first : InternSearchFrame before middle) (second : InternCandidateSkipPost middle out next) :
    InternSearchFrame before out :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,
    fun reg notDi notAx notSi notCx => (second.registers reg notDi notAx notSi notCx).trans
      (first.registers reg notDi notAx notSi notCx),
    second.direction.trans first.direction,second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

theorem intern_search_token {before out : State} {scratch : Nat} {token : List Byte}
    (rep : ScratchTokenRep before scratch token) (frame : InternSearchFrame before out) :
    ScratchTokenRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_,?_⟩
  · intro i inside
    simpa [frame.memory,frame.segments] using rep.bytes i inside
  · simpa [frame.memory,frame.segments] using rep.terminator

theorem intern_search_name {before out : State} {symbol : Nat} {name : List Byte}
    (rep : SymbolName before symbol name) (frame : InternSearchFrame before out) : SymbolName out symbol name := by
  apply symbolName_frame rep
  intro i inside
  rw [frame.memory,frame.segments]

theorem intern_search_code {before out : State} (code : RuntimeCodeLoaded before)
    (frame : InternSearchFrame before out) : RuntimeCodeLoaded out := by
  intro i inside
  simpa [frame.memory,frame.segments] using code i inside

/-- A matched return recovers the original search caller even after any number
of rejected candidates. It restores CX from the actual saved token slot. -/
theorem intern_search_matched_post {before middle out : State} {scratch symbol : Nat}
    (frame : InternSearchFrame before middle) (post : InternCandidateMatchedPost middle out scratch symbol) :
    InternCandidateMatchedPost before out scratch symbol := by
  have stack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  refine ⟨post.result,post.restored,?_,?_,?_,post.memory.trans frame.memory,
    post.segments.trans frame.segments,post.direction.trans frame.direction,
    post.interrupt.trans frame.interrupt,post.trap.trans frame.trap⟩
  · rw [post.returned,stack]
    unfold loadWord
    rw [frame.memory,frame.segments]
  · rw [post.stack,stack]
  · intro reg notAx notCx notSp notSi notDi
    exact (post.registers reg notAx notCx notSp notSi notDi).trans (frame.registers reg notDi notAx notSi notCx)

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_search_frame_refl
#print axioms SectorLisp.X86.intern_search_skip_frame
#print axioms SectorLisp.X86.intern_search_token
#print axioms SectorLisp.X86.intern_search_name
#print axioms SectorLisp.X86.intern_search_code
#print axioms SectorLisp.X86.intern_search_matched_post
