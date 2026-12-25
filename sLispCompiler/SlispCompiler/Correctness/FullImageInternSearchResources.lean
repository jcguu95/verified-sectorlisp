import SlispCompiler.Correctness.FullImageInternPreparationResources
import SectorLisp.X86.InternCandidateReload
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Intern temporarily uses CX as a string counter; aided by Muse Spark and Codex. -/
/-- Heap frontier is saved at SS:SP while real CX counts bytes. The projection
only expresses the heap register invariant; it is not a claimed CPU execution.
All actual RAM, segments, code, cache, namespace and stack resources remain. -/
structure FullImageInternSearchResources (image : Image) (semantic : RuntimeEvalState)
    (machine : State) (frontier : Word) (limit reserve : Nat) : Prop where
  projection : FullImageExecutionPre image semantic (setReg machine .cx frontier) limit reserve
  saved : loadWord machine .ss (machine.regs .sp)=frontier

theorem FullImageExecutionPre.intern_search_resources {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve)
    (saved : loadWord before .ss (before.regs .sp)=before.regs .cx) :
    FullImageInternSearchResources image semantic before (before.regs .cx) limit reserve := by
  exact ⟨pre.scratch_readonly compiled rfl rfl rfl rfl rfl rfl rfl,saved⟩

/-- Actual readonly candidate/count/compare/branch instructions retain the
saved-frontier resource contract even when CX, SI, AX and DI change. -/
theorem FullImageInternSearchResources.readonly_frame {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before out : State} {frontier : Word} {limit reserve : Nat}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before frontier limit reserve)
    (memory : out.memory=before.memory) (segments : out.segments=before.segments)
    (bp : out.regs .bp=before.regs .bp) (sp : out.regs .sp=before.regs .sp)
    (bx : out.regs .bx=before.regs .bx) (direction : out.flags.direction=before.flags.direction) :
    FullImageInternSearchResources image semantic out frontier limit reserve := by
  have projected : FullImageExecutionPre image semantic (setReg out .cx frontier) limit reserve := by
    exact pre.projection.scratch_readonly (out := setReg out .cx frontier) compiled memory segments rfl bp sp bx direction
  have saved : loadWord out .ss (out.regs .sp)=frontier := by
    simpa only [loadWord,memory,segments,sp] using pre.saved
  exact ⟨projected,saved⟩

private theorem word_reload_cancel (word : Word) : word+2-2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- POP SI/PUSH SI re-store exactly the bytes just read, including physical
wrap. This generic frame has no original-runtime entry or code premise. -/
theorem fullImage_intern_reload_frame (before : State) :
    (internCandidateReload2 before).memory=before.memory ∧
    (internCandidateReload2 before).segments=before.segments ∧
    (internCandidateReload2 before).flags=before.flags ∧
    (internCandidateReload2 before).regs .sp=before.regs .sp ∧
    (internCandidateReload2 before).regs .si=loadWord before .ss (before.regs .sp) ∧
    (∀ reg,reg≠.si → (internCandidateReload2 before).regs reg=before.regs reg) := by
  have memory : (internCandidateReload2 before).memory=before.memory := by
    change write16 before.memory (physical (before.segments .ss) (before.regs .sp+2-2))
      (loadWord before .ss (before.regs .sp))=before.memory
    rw [word_reload_cancel]
    exact write16_read_back before.memory (physical (before.segments .ss) (before.regs .sp))
  have stack : (internCandidateReload2 before).regs .sp=before.regs .sp := by
    change before.regs .sp+2-2=before.regs .sp
    exact word_reload_cancel _
  refine ⟨memory,rfl,rfl,stack,?_,?_⟩
  · change loadWord before .ss (before.regs .sp)=loadWord before .ss (before.regs .sp)
    rfl
  · intro reg notSi
    by_cases isSp : reg=.sp
    · subst reg;exact stack
    · simp [internCandidateReload1,internCandidateReload2,SectorLisp.X86.execute,
        readOperand,storeWord,setMemory,setReg,setIp,notSi,isSp]
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.intern_search_resources
#print axioms SlispCompiler.Correctness.FullImageInternSearchResources.readonly_frame
#print axioms SlispCompiler.Correctness.fullImage_intern_reload_frame
