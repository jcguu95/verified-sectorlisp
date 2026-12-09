import SectorLisp.X86.GetObjectDispatch
import SectorLisp.X86.InternProcedure

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Exactness of the two actual CMP/JE instructions includes all status
flags, beyond the weaker read-only transport contract. Neither opcode has
an undefined AF choice. -/
theorem get_object_dispatch_actual_exact {st out : State} (code : RuntimeCodeLoaded st)
    (entry : st.ip=185) (actual : ArchitectureCore.Steps 2 st out) : out=getObjectDispatch st := by
  have compareIp : (getObjectCompare st).ip=187 := by change st.ip+2=187; rw [entry]; rfl
  have compareCode : RuntimeCodeLoaded (getObjectCompare st) := code
  have first : FullCore.step st=some (getObjectCompare st) := by
    apply FullCore.runtime_step_window (instruction := .core (.aluByte .cmp .al (.immediate (BitVec.ofNat 8 40))))
      (length := 2) code 185 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (getObjectCompare st)=some (getObjectDispatch st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (BitVec.ofNat 16 99)))
      (length := 2) compareCode 187 2 compareIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  exact ArchitectureCore.full_trace_exact (.succ first (.succ second (.zero _))) actual

theorem get_object_token_rep {before middle : State} {scratch : Nat} {token : List Byte}
    (rep : ScratchTokenRep before scratch token) (frame : GetObjectDispatchPost before middle) :
    ScratchTokenRep middle scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_,?_⟩
  · intro i inside
    simpa only [frame.memory,frame.segments] using rep.bytes i inside
  · simpa only [frame.memory,frame.segments] using rep.terminator

theorem get_object_symbol_scan {before middle : State} {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep before 0 records finish) (frame : GetObjectDispatchPost before middle) :
    SymbolScanRep middle 0 records finish := by
  refine ⟨rep.chain,?_,?_,rep.bounded⟩
  · intro symbol name member
    have old := rep.names symbol name member
    refine ⟨symbolName_frame old.1 ?_,old.2⟩
    intro i inside
    rw [frame.memory,frame.segments]
  · simpa only [frame.memory,frame.segments] using rep.terminal

/-- Conditional append resources are transported through the true read-only
reader branch, including the originally zero next-empty byte and stack extent. -/
theorem get_object_append_resources {semantic : AssemblyLisp.EvalState} {before middle : State}
    {scratch finish : Nat} {token : List Byte}
    (resources : InternAppendResources semantic before scratch finish token)
    (frame : GetObjectDispatchPost before middle) : InternAppendResources semantic middle scratch finish token := by
  refine ⟨resources.sourceEnd,resources.destinationEnd,resources.codeSeparate,resources.tokenSeparate,
    ?_,resources.fields,?_⟩
  · simpa only [frame.registers] using resources.stackSeparate
  · simpa only [frame.memory,frame.segments] using resources.empty

/-- The semantic BP update is the same original DI-CX+1 on both sides of
reader dispatch. The complete actual Intern post is rooted back at the true
GetObject caller, retaining all heap/table/token/stack/word frames. -/
theorem get_object_intern_post {semantic : AssemblyLisp.EvalState} {before middle out : State}
    {scratch finish : Nat} {token : List Byte} {records : List (Nat × List Byte)}
    (frame : GetObjectDispatchPost before middle)
    (post : InternProcedurePost semantic middle out scratch finish token records) :
    InternProcedurePost semantic before out scratch finish token records := by
  have cacheState : internPreparedState semantic middle=internPreparedState semantic before := by
    simp only [internPreparedState,frame.registers]
  have loadFrame : ∀ offset : Word, loadWord middle .ss offset=loadWord before .ss offset := by
    intro offset
    simp only [loadWord,frame.memory,frame.segments]
  refine ⟨?_,post.code,post.result,post.resultBound,post.restored.trans (congrFun frame.registers .cx),
    ?_,?_,post.tokenRep,post.scanRep,post.firstMatch,?_,post.segments.trans frame.segments,
    post.direction.trans frame.direction,post.interrupt.trans frame.interrupt,post.trap.trans frame.trap,?_⟩
  · rw [← cacheState]
    exact post.representation
  · rw [post.returned,frame.registers]
    exact loadFrame _
  · rw [post.stack,frame.registers]
  · intro reg notAx notCx notSp notSi notDi notBp
    exact (post.registers reg notAx notCx notSp notSi notDi notBp).trans (congrFun frame.registers reg)
  · intro offset above bounded
    have actualAbove : (middle.regs .sp).toNat ≤ offset.toNat := by simpa only [frame.registers] using above
    exact (post.callerWords offset actualAbove bounded).trans (loadFrame offset)

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_dispatch_actual_exact
#print axioms SectorLisp.X86.get_object_token_rep
#print axioms SectorLisp.X86.get_object_symbol_scan
#print axioms SectorLisp.X86.get_object_append_resources
#print axioms SectorLisp.X86.get_object_intern_post
