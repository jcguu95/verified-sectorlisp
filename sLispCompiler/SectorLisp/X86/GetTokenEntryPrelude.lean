import SectorLisp.X86.GetTokenSpacePrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

structure GetTokenEnterPost (before out : State) : Prop where
  entry : out.ip=88
  destination : out.regs .di=before.regs .cx
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  flags : out.flags=before.flags
  registers : ∀ reg, reg ≠ .di → out.regs reg=before.regs reg

/-- Actual86 MOV DI,CX is performed once, before the repeat88 loop.
All one-step architecture traces agree on this state; no input or BIOS answer
is assumed, and the original caller RAM/flags/registers are retained. -/
theorem get_token_enter_execution {before : State} (code : RuntimeCodeLoaded before) (entry : before.ip=86)
    (world : BiosWorld) : ArchitectureCore.Steps 1 before (getTokenEnter before) ∧
    BiosExecution 1 before (getTokenEnter before) world world [] ∧ RuntimeCodeLoaded (getTokenEnter before) ∧
    GetTokenEnterPost before (getTokenEnter before) ∧
    (∀ actual, ArchitectureCore.Steps 1 before actual → actual=getTokenEnter before ∧
      BiosExecution 1 before actual world world [] ∧ GetTokenEnterPost before actual) := by
  have runtime : RuntimeCore.Steps 1 before (getTokenEnter before) :=
    .succ ⟨false,get_token_site_step code .enter entry false⟩ (.zero _)
  have post : GetTokenEnterPost before (getTokenEnter before) := by
    refine ⟨?_,?_,rfl,rfl,rfl,?_⟩
    · change before.ip+2=88
      rw [entry]
      rfl
    · rfl
    · intro reg apart
      change (if reg=.di then before.regs .cx else before.regs reg)=before.regs reg
      simp only [if_neg apart]
  have bios := bios_execution_base_steps runtime world
  have outCode : RuntimeCodeLoaded (getTokenEnter before) := code
  refine ⟨bios_execution_steps bios,bios,outCode,post,?_⟩
  intro actual observed
  cases observed with
  | succ first final =>
    obtain ⟨choice,same⟩ := get_token_site_actual code .enter entry first
    have fixed : RuntimeCore.execute choice (getTokenSiteInstruction .enter) 2 before=getTokenEnter before := rfl
    simp only [getTokenSiteLength] at same
    rw [fixed] at same
    cases final
    refine ⟨same,?_,?_⟩
    all_goals rw [same]
    · exact bios
    · exact post

/-- DI is scratch metadata; its actual initialization changes neither the
allocated heap nor the atomic fields/cache representation. -/
theorem get_token_enter_eval_memory {semantic : AssemblyLisp.EvalState} {before out : State}
    (rep : EvalMemoryRep semantic before) (post : GetTokenEnterPost before out) : EvalMemoryRep semantic out := by
  refine ⟨?_,?_,(post.registers .bp (by decide)).trans rep.cache⟩
  · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
      (post.registers .cx (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
    intro address car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
  · intro symbol car cdr defined
    simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_enter_execution
#print axioms SectorLisp.X86.get_token_enter_eval_memory
