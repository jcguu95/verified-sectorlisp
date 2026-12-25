import SectorLisp.X86.CdrMachine
import SectorLisp.X86.BuiltinApplyFrame

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A genuine read-only Assoc-style result frame and current evaluator memory
supply a primitive Apply post. DI/SI may change; the caller's words do not. -/
theorem readonly_assoc_apply_post {semantic : AssemblyLisp.EvalState} {before out : State} {result : Ptr}
    (rep : EvalMemoryRep semantic out) (code : RuntimeCodeLoaded before)
    (post : AssocPost before out semantic.data.heap semantic.data.next result) :
    ApplyProcedurePost semantic semantic before out result := by
  refine ⟨rep,?_,post.resultWord,post.resultBound,post.returned,post.stack,
    post.registers .bx (by decide) (by decide) (by decide) (by decide),post.segments,
    post.direction,post.interrupt,post.trap,?_,Nat.le_refl _,?_⟩
  · intro i bounded
    simpa [post.memory,post.segments] using code i bounded
  · intro offset above bounded
    unfold loadWord
    rw [post.memory,post.segments]
  · intro address old
    rfl

/-- Real SCASW384/MOV385/RET387 CDR yields the procedure post, allowing DI
advance while retaining caller bytes. ES comparison data are unconstrained. -/
theorem cdr_procedure_execution {semantic : AssemblyLisp.EvalState} {st : State} {pointer car cdr : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr))
    (pointerWord : st.regs .di = encodePtr pointer) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 384) :
    ArchitectureCore.Steps 3 st (cdrRun st) ∧ ApplyProcedurePost semantic semantic st (cdrRun st) cdr := by
  obtain ⟨trace,outRep,word,bound,returned,stack,exactTrace⟩ := cdr_execution rep cell pointerWord forward code entry
  have frame := car_result (cdr1 st)
  have post : AssocPost st (cdrRun st) semantic.data.heap semantic.data.next cdr := by
    refine ⟨outRep.heap,word,bound,returned,stack,frame.2.2.2.1,frame.2.2.2.2.1,?_,?_,?_,?_⟩
    · intro reg apartAx apartDi apartSi apartSp
      have same := frame.2.2.2.2.2.2 reg apartAx apartSp
      unfold cdrRun
      rw [same]
      cases reg <;> simp_all [cdr1,FullCore.execute,scaswData,setReg,setFlags,setIp]
    · exact (congrArg (fun flags => flags.direction) frame.2.2.2.2.2.1).trans
        (scaswData_control_flags st).1
    · exact (congrArg (fun flags => flags.interrupt) frame.2.2.2.2.2.1).trans
        (scaswData_control_flags st).2.1
    · exact (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.1).trans
        (scaswData_control_flags st).2.2
  exact ⟨trace,readonly_assoc_apply_post outRep code post⟩

theorem cdr_procedure_actual_post {semantic : AssemblyLisp.EvalState} {st out : State} {pointer car cdr : Ptr}
    (rep : EvalMemoryRep semantic st) (cell : AssemblyLisp.fetch semantic pointer = some (car,cdr))
    (pointerWord : st.regs .di = encodePtr pointer) (forward : st.flags.direction = false)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 384) (actual : ArchitectureCore.Steps 3 st out) :
    ApplyProcedurePost semantic semantic st out cdr := by
  rw [(cdr_steps code entry).2 out actual]
  exact (cdr_procedure_execution rep cell pointerWord forward code entry).2

end SectorLisp.X86

#print axioms SectorLisp.X86.readonly_assoc_apply_post
#print axioms SectorLisp.X86.cdr_procedure_execution
#print axioms SectorLisp.X86.cdr_procedure_actual_post
