import SectorLisp.X86.EvCadrMachine
import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.BiosFullFirstStopExact

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Real POP404/CDR405/CAR407 consume three instructions of an arbitrary
actual first-stop trace. The inputs after POP use the actual restored SP
bound. The same remaining trace, endpoint, world and events reach Eval409. -/
theorem evcadr_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=404)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (restoredBound : (before.regs .sp+2).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evCadr3 before) actual world after events ∧
      RuntimeCodeLoaded (evCadr3 before) ∧ (evCadr3 before).ip=409 := by
  have firstCode : RuntimeCodeLoaded (evCadr1 before) := code
  have secondCode : RuntimeCodeLoaded (evCadr2 before) := firstCode
  have firstIp : (evCadr1 before).ip=405 := by evcadr_simp; rw [entry]; rfl
  have secondIp : (evCadr2 before).ip=407 := by evcadr_simp; rw [entry]; rfl
  have firstSp : (evCadr1 before).regs .sp=before.regs .sp+2 := by evcadr_simp
  have secondSp : (evCadr2 before).regs .sp=before.regs .sp+2 := by evcadr_simp
  obtain ⟨count1,cost1,tail1⟩ := bios_full_until_cpu_head (evcadr_site_step code .restore entry)
    (excluded _ bounded) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_full_until_cpu_head (evcadr_site_step firstCode .tail firstIp)
    (excluded _ (by simpa only [firstSp] using restoredBound)) tail1
  obtain ⟨remaining,cost3,tail⟩ := bios_full_until_cpu_head (evcadr_site_step secondCode .body secondIp)
    (excluded _ (by simpa only [secondSp] using restoredBound)) tail2
  have known := evcadr_steps code entry
  exact ⟨remaining,by omega,tail,known.2.2.2.1,known.2.2.1⟩

/-- The current post-Pairlis heap and real saved SS:SP word derive the body
expression, not the old body pointer. The original caller's stack allowance
is transported through the actual restored-SP identity and semantic atomic
frame, supplying any admitted body reserve at409. Names and full spare RAM
are derived from the readonly actual instructions. No successful body Eval
count, endpoint or result is assumed; its uniform IH is the next obligation. -/
theorem runtime_evcadr_original_room_bounded_until {halt : State → Prop}
    {input semantic : AssemblyConcrete.RuntimeEvalState} {original before actual : State}
    {limit reserve bodyReserve ceiling count : Nat} {environment saved ignored bodyTail body rest : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=404)
    (originalRoom : RuntimeStackRoom input original limit bodyReserve)
    (fields : semantic.eval.atomicFields=input.eval.atomicFields)
    (restoredStack : before.regs .sp+2=original.regs .sp)
    (savedWord : loadWord before .ss (before.regs .sp)=encodePtr saved)
    (currentTail : AssemblyLisp.fetch semantic.eval saved=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (bounded : (before.regs .sp).toNat≤ceiling) (originalBound : (original.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evCadr3 before) actual world after events ∧
      EvCadrPost semantic.eval before (evCadr3 before) bodyTail body ∧
      RuntimeEvalEntry semantic (evCadr3 before) limit bodyReserve body environment := by
  obtain ⟨remaining,cost,tail,code,ip⟩ := evcadr_bounded_until parent.code entry bounded
    (by simpa only [restoredStack] using originalBound) excluded observed
  have post := (evcadr_execution parent.representation.runtime.evaluation parent.code entry parent.bx
    savedWord currentTail currentBody).2.1
  have rep := runtime_spare_readonly_rep parent.representation post.representation post.memory post.segments
  have stack : (evCadr3 before).regs .sp=original.regs .sp-BitVec.ofNat 16 0 := by
    simpa using post.stack.trans restoredStack
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := bodyReserve)
    originalRoom (by omega) stack fields
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨remaining,cost,tail,post,⟨common,post.entry,post.expression,post.expressionBound⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcadr_bounded_until
#print axioms SectorLisp.X86.runtime_evcadr_original_room_bounded_until
