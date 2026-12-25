import SectorLisp.X86.ResolveFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The Assoc caller resumes with the real POP SI at 333. -/
def resolveReturnRestore (st : State) := execute (.pop .si) 1 st

structure ResolveReturnFrame (before out : State) : Prop where
  arguments : out.regs .si = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+2
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .si → reg ≠ .sp → out.regs reg = before.regs reg
  flags : out.flags = before.flags

theorem resolve_restore_frame (st : State) : ResolveReturnFrame st (resolveReturnRestore st) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl⟩
  intro reg apartSi apartSp
  cases reg <;> simp_all [resolveReturnRestore,SectorLisp.X86.execute,loadWord,setReg,setIp]

/-- This step reads the actual stack word; no restoration value is supplied
as an instruction specification. All architecture observations are exact. -/
theorem resolve_restore_steps {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 333) :
    ArchitectureCore.Steps 1 st (resolveReturnRestore st) ∧
    (resolveReturnRestore st).ip = 334 ∧ RuntimeCodeLoaded (resolveReturnRestore st) ∧
    (∀ actual, ArchitectureCore.Steps 1 st actual → actual = resolveReturnRestore st) := by
  have step : FullCore.step st = some (resolveReturnRestore st) := by
    change FullCore.step st = some (FullCore.execute (.core (.pop .si)) 1 st)
    apply FullCore.runtime_step_window loaded 333 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 1 st (resolveReturnRestore st) := .succ step (.zero _)
  have ip : (resolveReturnRestore st).ip = 334 := by
    simp [resolveReturnRestore,SectorLisp.X86.execute,setReg,setIp,entry]
  exact ⟨ArchitectureCore.base_steps_lift (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)),
    ip,loaded,fun actual observed => ArchitectureCore.full_trace_exact trace observed⟩

/-- POP changes neither current semantic memory nor frontier/BP. Its AX is
still the result supplied by the separately proved actual Assoc execution. -/
theorem resolve_restore_eval_memory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) : EvalMemoryRep semantic (resolveReturnRestore st) := by
  refine ⟨?_,rep.atomic,rep.cache⟩
  exact ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,
    rep.heap.children,rep.heap.encoded⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_restore_frame
#print axioms SectorLisp.X86.resolve_restore_steps
#print axioms SectorLisp.X86.resolve_restore_eval_memory
