import SectorLisp.X86.BuiltinHeaderObserved
import SectorLisp.X86.ApplyResolveDispatch
import SectorLisp.X86.RuntimeCallEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual CMP251/JA254 consume two instructions of the original first-stop
trace. Bounded high symbol identity derives resolve329; both input stack
heights remain below the outer ceiling and the same remainder is retained. -/
theorem builtin_resolve_bounded_until {halt : State → Prop} {ceiling count symbol : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (word : before.regs .ax=encodePtr (.atom symbol)) (high : 50<symbol) (symbolBound : symbol<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=251)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (builtinHeader2 before) actual world after events ∧
      RuntimeCodeLoaded (builtinHeader2 before) ∧ PairlisControlFrame before (builtinHeader2 before) ∧
      (builtinHeader2 before).ip=329 := by
  have ips := resolve_builtin_dispatch_ips word high symbolBound entry
  obtain ⟨count1,cost1,tail1⟩ := builtin_fixed_until_cpu_head code .limit entry (excluded _ bounded)
    (by decide) (by decide) (by decide) observed
  change BiosExecutionUntil halt count1 (builtinHeader1 before) actual world after events at tail1
  have firstFrame : (builtinHeader1 before).memory=before.memory ∧
      (builtinHeader1 before).segments=before.segments := by
    simpa only [builtinHeader1,builtinSiteLength] using builtin_site_memory_frame .limit false before
  have firstCode : RuntimeCodeLoaded (builtinHeader1 before) := by
    intro index inside
    simpa only [firstFrame.1,firstFrame.2] using code index inside
  have firstSp : (builtinHeader1 before).regs .sp=before.regs .sp := rfl
  obtain ⟨remaining,cost2,tail2⟩ := builtin_fixed_until_cpu_head firstCode .resolve ips.1
    (excluded _ (by simpa only [firstSp] using bounded)) (by decide) (by decide) (by decide) tail1
  change BiosExecutionUntil halt remaining (builtinHeader2 before) actual world after events at tail2
  have frame := resolve_builtin_control_frame before
  have outCode : RuntimeCodeLoaded (builtinHeader2 before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨remaining,by omega,tail2,outCode,frame,ips.2⟩

/-- Every arbitrary actual named-function Apply trace consumes its own
TEST/JNS/CMP/JA four-instruction dispatch. The observed TEST AF is recovered;
the real CMP overwrites arithmetic flags and proves equality with the canonical
resolve prefix. Same actual world/events/endpoint and guarded tail survive. -/
theorem apply_resolve_bounded_until {halt : State → Prop} {ceiling count symbol : Nat}
    {semantic : AssemblyLisp.EvalState} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before) (word : before.regs .ax=encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol=.resolve) (symbolBound : symbol<32768)
    (code : RuntimeCodeLoaded before) (entry : before.ip=334)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (applyResolvePrefix false before) actual world after events ∧
      ApplyTailFrame semantic semantic before (applyResolvePrefix false before) ∧
      (applyResolvePrefix false before).ip=329 := by
  obtain ⟨auxiliary,headerCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,target,dispatchRun⟩ :=
    apply_bounded_until_dispatch code entry bounded excluded observed
  have dispatchWord := (congrFun dispatchFrame.registers .ax).trans word
  have dispatchSp := congrFun dispatchFrame.registers .sp
  have dispatchIp := apply_atom_dispatch_ip word symbolBound entry auxiliary
  obtain ⟨remaining,headerCost,tail,headerCode,headerFrame,headerIp⟩ :=
    builtin_resolve_bounded_until dispatchWord ((AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind)
      symbolBound dispatchCode dispatchIp
      (by simpa only [dispatchSp] using bounded) excluded dispatchTail
  change BiosExecutionUntil halt remaining (applyResolvePrefix auxiliary before) actual world after events at tail
  rw [apply_resolve_prefix_auxiliary word symbolBound entry auxiliary] at tail
  have complete := apply_resolve_prefix_execution rep word kind symbolBound code entry
  exact ⟨remaining,by omega,tail,complete.2.2.1,complete.2.1⟩

/-- The observed resolve329 prefix derives its own full common call pre.
Read-only memory/control transport retains names/spare, environment and the
whole parent stack allowance for the later real PUSH/CALL Assoc stores. -/
theorem runtime_apply_resolve_observed_dispatch {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count symbol : Nat}
    {arguments environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom symbol) arguments environment)
    (kind : AssemblyLisp.builtinKind symbol=.resolve)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (applyResolvePrefix false before) actual world after events ∧
      ApplyTailFrame semantic.eval semantic.eval before (applyResolvePrefix false before) ∧
      RuntimeCallPre semantic (applyResolvePrefix false before) limit reserve environment ∧
      (applyResolvePrefix false before).ip=329 := by
  have symbolBound : symbol<32768 := parent.functionBound
  obtain ⟨remaining,cost,tail,post,ip⟩ := apply_resolve_bounded_until parent.representation.runtime.evaluation
    parent.functionWord kind symbolBound parent.code parent.entry bounded excluded observed
  have frame := apply_resolve_prefix_frame before false
  have rep := runtime_spare_readonly_rep parent.representation post.representation frame.memory frame.segments
  have stack : (applyResolvePrefix false before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using congrFun frame.registers .sp
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := reserve)
    parent.room (by omega) stack rfl
  have common := runtime_call_pre_control_frame parent.toRuntimeCallPre rep room post.code frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)
  exact ⟨remaining,cost,tail,post,common,ip⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.builtin_resolve_bounded_until
#print axioms SectorLisp.X86.apply_resolve_bounded_until
#print axioms SectorLisp.X86.runtime_apply_resolve_observed_dispatch
