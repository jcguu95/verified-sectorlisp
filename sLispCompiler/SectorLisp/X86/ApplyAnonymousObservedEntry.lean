import SectorLisp.X86.ApplyBuiltinUntilEntry
import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.ApplyAnonymousLowerFrame
import SectorLisp.X86.RuntimeCallEntry

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The four fetched anonymous setup instructions consume the actual outer
first-stop execution. PUSH writes the saved function tail at the true SP-2;
the same endpoint, BIOS world and ordered events remain in the guarded tail.
No four-step prefix, successful continuation or remaining count is an input. -/
theorem apply_lambda_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {heap : Heap} {next : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=338)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (applyLambda4 before) actual world after events ∧
      RuntimeCodeLoaded (applyLambda4 before) ∧ (applyLambda4 before).ip=344 := by
  have firstCode : RuntimeCodeLoaded (applyLambda1 before) := code
  have secondCode : RuntimeCodeLoaded (applyLambda2 before) := firstCode
  have firstSp : (applyLambda1 before).regs .sp=before.regs .sp := by apply_lambda_simp
  have secondSp : (applyLambda2 before).regs .sp=before.regs .sp := by apply_lambda_simp
  have thirdSp : (applyLambda3 before).regs .sp=before.regs .sp-2 := by apply_lambda_simp
  have pushLayout : StackWordLayout (applyLambda2 before) ((applyLambda2 before).regs .sp-2) :=
    stack_decrement_layout (st := applyLambda2 before) cs ss 2
      (by rw [secondSp]; omega) (by rw [secondSp]; exact upper)
  have thirdCode : RuntimeCodeLoaded (applyLambda3 before) :=
    push_runtime_loaded secondCode pushLayout (.reg .di) 1
  have firstIp : (applyLambda1 before).ip=339 := by apply_lambda_simp; rw [entry]; rfl
  have secondIp : (applyLambda2 before).ip=341 := by apply_lambda_simp; rw [entry]; rfl
  have thirdIp : (applyLambda3 before).ip=342 := by apply_lambda_simp; rw [entry]; rfl
  have decrement : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head
    (apply_lambda_site_step code .function entry) (excluded _ bounded) observed
  change BiosExecutionUntil halt count1 (applyLambda1 before) actual world after events at tail1
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head
    (apply_lambda_site_step firstCode .tail firstIp)
    (excluded _ (by simpa only [firstSp] using bounded)) tail1
  change BiosExecutionUntil halt count2 (applyLambda2 before) actual world after events at tail2
  obtain ⟨count3,cost3,tail3⟩ := bios_until_full_cpu_head
    (apply_lambda_site_step secondCode .save secondIp)
    (excluded _ (by simpa only [secondSp] using bounded)) tail2
  change BiosExecutionUntil halt count3 (applyLambda3 before) actual world after events at tail3
  obtain ⟨remaining,cost4,tail⟩ := bios_until_full_cpu_head
    (apply_lambda_site_step thirdCode .parameters thirdIp)
    (excluded _ (by rw [thirdSp,decrement]; omega)) tail3
  change BiosExecutionUntil halt remaining (applyLambda4 before) actual world after events at tail
  have actualCost : count=4+remaining := by omega
  have complete := apply_lambda_execution rep code entry cs ss lower upper
  exact ⟨remaining,actualCost,tail,complete.2.2.2.1,complete.2.2.2.2.1⟩

/-- An arbitrary observed anonymous Apply334 execution determines its own TEST
AF and six-instruction prefix. The represented source cell forces cons338;
the actual PUSH supplies the Pairlis344 saved tail and SP. Original reserve6
protects names and the inclusive spare interval, and derives reserve4 at SP-2.
This is an entry theorem; finite Pairlis and recursive body Eval remain open. -/
theorem runtime_apply_anonymous_observed_entry {halt : State → Prop}
    {semantic : RuntimeEvalState} {before actual : State} {limit reserve ceiling count address : Nat}
    {tag functionTail parameters savedBodyTail arguments environment : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit reserve (.cell address) arguments environment)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (tailCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (covered : 6≤reserve)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=6+remaining ∧
      BiosExecutionUntil halt remaining (applyAnonymousPrefix auxiliary before) actual world after events ∧
      ApplyAnonymousPost semantic.eval before (applyAnonymousPrefix auxiliary before)
        functionTail parameters (runtimeNames semantic) semantic.finish ∧
      RuntimeSpareRep semantic (applyAnonymousPrefix auxiliary before) limit ∧
      RuntimeCallPre semantic (applyAnonymousPrefix auxiliary before) limit 4 environment ∧
      (applyAnonymousPrefix auxiliary before).ip=344 ∧
      (applyAnonymousPrefix auxiliary before).regs .di=encodePtr parameters ∧
      (applyAnonymousPrefix auxiliary before).regs .si=encodePtr arguments ∧
      loadWord (applyAnonymousPrefix auxiliary before) .ss
        ((applyAnonymousPrefix auxiliary before).regs .sp)=encodePtr functionTail ∧
      (applyAnonymousPrefix auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 ∧
      ArchitectureCore.Steps 6 before (applyAnonymousPrefix auxiliary before) := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 6) covered
  obtain ⟨auxiliary,dispatchCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,target,dispatchSteps⟩ :=
    apply_bounded_until_dispatch parent.code parent.entry bounded excluded observed
  have dispatchRep := pairlis_control_eval_memory parent.representation.runtime.evaluation dispatchFrame
  have dispatchIp := apply_cell_dispatch parent.representation.runtime.evaluation.heap functionCell
    parent.functionWord parent.entry auxiliary
  have dispatchSp := congrFun dispatchFrame.registers .sp
  obtain ⟨remaining,lambdaCost,tail,lambdaCode,lambdaIp⟩ := apply_lambda_bounded_until
    dispatchRep.heap dispatchCode dispatchIp
    ((congrFun dispatchFrame.segments .cs).trans parent.cs)
    ((congrFun dispatchFrame.segments .ss).trans parent.ss)
    (by rw [dispatchSp]; exact floor.1) (by rw [dispatchSp]; exact parent.room.upper)
    (by simpa only [dispatchSp] using bounded) excluded dispatchTail
  change BiosExecutionUntil halt remaining (applyAnonymousPrefix auxiliary before) actual world after events at tail
  have actualCost : count=6+remaining := by omega
  have table : SymbolTableRep before (runtimeNames semantic) semantic.finish :=
    symbol_scan_to_table parent.representation.runtime.symbols
  have ordered := parent.representation.spare.ordered
  have separate : semantic.finish≤(before.regs .sp).toNat-6 := by omega
  have complete := apply_anonymous_execution parent.representation.runtime.evaluation
    functionCell tailCell parent.functionWord parent.code parent.entry parent.bx parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2 table separate auxiliary
  have post := complete.2.1
  have lowerFrame := apply_anonymous_runtime_lower_frame parent.representation.runtime.evaluation.heap.ds
    parent.ss floor.1 parent.room.upper parent.representation.spare.bounded (by have f := floor.2.1; omega) auxiliary
  have represented := runtime_lower_frame_rep (output := semantic) parent.representation
    post.representation rfl rfl lowerFrame
  have stack : (applyAnonymousPrefix auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 := by
    simpa using post.stack
  have room := runtime_stack_room_child (output := semantic) (offset := 2) (childReserve := 4)
    parent.room (by simpa using covered) stack rfl
  have common := runtime_call_pre_control_frame parent.toRuntimeCallPre represented room post.code
    post.segments post.bx post.direction post.environment
  exact ⟨auxiliary,remaining,actualCost,tail,post,represented,common,post.entry,post.parameters,
    post.arguments.trans parent.argumentsWord,post.savedTail,stack,complete.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_lambda_bounded_until
#print axioms SectorLisp.X86.runtime_apply_anonymous_observed_entry
