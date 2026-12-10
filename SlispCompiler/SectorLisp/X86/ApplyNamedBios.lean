import SectorLisp.X86.ApplyNamedProcedure
import SectorLisp.AssemblyCarFirstEval

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem apply_named_bios_runtime_append {n m : Nat} {st middle out : State}
    (first : RuntimeCore.Steps n st middle) (second : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) st out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ instruction (ih second)

/-- Shared Apply TEST/JNS is CPU-only for every TEST AF choice. -/
theorem apply_dispatch_runtime {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 334) (auxiliary : Bool) :
    RuntimeCore.Steps 2 st (applyDispatch auxiliary st) := by
  have firstCode : RuntimeCodeLoaded (applyTest auxiliary st) := loaded
  exact .succ ⟨auxiliary,apply_dispatch_site_step loaded .test entry auxiliary⟩
    (.succ ⟨false,apply_dispatch_site_step firstCode .branch (apply_test_ip auxiliary entry) false⟩ (.zero _))

/-- The four real high-symbol dispatch instructions preserve the world and
reach resolve329. Its semantic/caller frame is recovered from the existing
all-architecture post for this actual CPU endpoint. -/
theorem resolve_dispatch_bios {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    (rep : EvalMemoryRep semantic st) (word : st.regs .ax = encodePtr (.atom symbol))
    (kind : AssemblyLisp.builtinKind symbol = .resolve) (bounded : symbol < 32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) (auxiliary : Bool) :
    BiosExecution 4 st (builtinHeader2 (applyDispatch auxiliary st)) semantic.world semantic.world [] ∧
      ResolveDispatchPost semantic st (builtinHeader2 (applyDispatch auxiliary st)) := by
  have above := (AssemblyLisp.builtin_dispatch_cases symbol).1.mp kind
  have dispatch := apply_dispatch_tail_frame rep code auxiliary
  have control := apply_dispatch_frame auxiliary st
  have sourceWord := (congrFun control.registers .ax).trans word
  have sourceIp := apply_atom_dispatch_ip word bounded entry auxiliary
  have ips := resolve_builtin_dispatch_ips sourceWord above bounded sourceIp
  have firstCode : RuntimeCodeLoaded (builtinHeader1 (applyDispatch auxiliary st)) := dispatch.code
  have tail : RuntimeCore.Steps 2 (applyDispatch auxiliary st) (builtinHeader2 (applyDispatch auxiliary st)) :=
    .succ ⟨false,builtin_site_step dispatch.code .limit sourceIp false⟩
      (.succ ⟨false,builtin_site_step firstCode .resolve ips.1 false⟩ (.zero _))
  have bios := bios_execution_base_steps
    (apply_named_bios_runtime_append (apply_dispatch_runtime code entry auxiliary) tail) semantic.world
  obtain ⟨out,steps,post,allActual⟩ := resolve_dispatch_execution rep word kind bounded code entry
  exact ⟨bios,allActual _ (bios_execution_steps bios)⟩

/-- Real dispatch plus the existing resolve association BIOS proof, with
original caller entry post recovered from the concrete combined execution. -/
theorem apply_named_entry_bios {semantic : AssemblyLisp.EvalState} {st : State}
    {symbol : Nat} {arguments environment function : Ptr} {misses : Nat}
    (rep : EvalMemoryRep semantic st) (kind : AssemblyLisp.builtinKind symbol = .resolve)
    (lookup : AssemblyLisp.AssocCount semantic.data.heap (.atom symbol) environment function misses)
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol < 32768)
    (argumentWord : st.regs .si = encodePtr arguments) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4) :
    ∃ out : State, BiosExecution (4*misses+15) st out semantic.world semantic.world [] ∧
      ResolveApplyEntryPost semantic st out function arguments environment := by
  have dispatch := resolve_dispatch_bios rep word kind bounded code entry false
  let source := builtinHeader2 (applyDispatch false st)
  have post : ResolveDispatchPost semantic st source := dispatch.2
  have sourceLower : 516 ≤ (source.regs .sp).toNat := by rw [post.frame.stack]; exact lower
  have sourceUpper : (source.regs .sp).toNat+1 < 32768 := by rw [post.frame.stack]; exact upper
  have sourceAtomic : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (source.regs .sp).toNat-4 := by
    intro symbol car cdr found
    rw [post.frame.stack]
    exact atomicBelow symbol car cdr found
  have keyBound : PtrInHeap semantic.data.next (.atom symbol) := bounded
  obtain ⟨out,lookupSteps,lookupBios,lookupPost,allLookup⟩ := resolve_association_execution lookup post.frame.representation
    ((congrFun post.control.registers .ax).trans word) keyBound
    ((congrFun post.control.registers .si).trans argumentWord) argumentBound
    ((congrFun post.control.registers .dx).trans environmentWord) post.frame.code post.entry
    (post.frame.bx.trans bx) (by rw [post.frame.segments]; exact es) (post.frame.direction.trans forward)
    ((congrFun post.frame.segments .cs).trans cs) ((congrFun post.frame.segments .ss).trans ss)
    sourceLower sourceUpper sourceAtomic semantic.world
  have bios : BiosExecution (4*misses+15) st out semantic.world semantic.world [] := by
    simpa only [List.nil_append,show 4+(4*misses+11)=4*misses+15 from by omega] using
      bios_execution_append dispatch.1 lookupBios
  obtain ⟨entryState,prefixRun,entryPost,allActual⟩ := apply_named_entry_execution rep kind lookup word bounded
    argumentWord argumentBound environmentWord code entry bx es forward cs ss lower upper atomicBelow
  exact ⟨out,bios,allActual out (bios_execution_steps bios)⟩

/-- Named function lookup and genuine recursive Apply BIOS execution.
The child count includes firmware; ordered events, semantic world and the
original caller post are preserved. The recursive IH remains explicit. -/
theorem apply_car_first_named_bios_of_apply {effects : AssemblyLisp.PrimitiveEffects}
    {semantic output : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments environment function result : Ptr} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic st) (kind : AssemblyLisp.builtinKind symbol = .resolve)
    (lookup : AssemblyLisp.Assoc semantic.data.heap (.atom symbol) environment function)
    (word : st.regs .ax = encodePtr (.atom symbol)) (bounded : symbol < 32768)
    (argumentWord : st.regs .si = encodePtr arguments) (argumentBound : PtrInHeap semantic.data.next arguments)
    (environmentWord : st.regs .dx = encodePtr environment)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334)
    (bx : st.regs .bx = 2) (es : st.segments .es = st.segments .ds)
    (forward : st.flags.direction = false) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 516 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (atomicBelow : ∀ symbol car cdr, semantic.atomicFields symbol = some (car,cdr) →
      symbol+3 < (st.regs .sp).toNat-4)
    (recursiveApply : AssemblyLisp.CarFirst.Apply effects semantic function arguments environment output result events)
    (applyMachine : ∀ entryState : State,
      ResolveApplyEntryPost semantic st entryState function arguments environment →
      ∃ (applySteps : Nat) (out : State),
        BiosExecution applySteps entryState out semantic.world output.world events ∧
        ApplyProcedurePost semantic output entryState out result) :
    ∃ (misses applySteps : Nat) (out : State),
      BiosExecution ((4*misses+15)+applySteps) st out semantic.world output.world events ∧
      ArchitectureCore.Steps ((4*misses+15)+applySteps) st out ∧
      ApplyProcedurePost semantic output st out result ∧
      AssemblyLisp.CarFirst.Apply effects semantic (.atom symbol) arguments environment output result events := by
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics lookup
  obtain ⟨entryState,prefixBios,entryPost⟩ := apply_named_entry_bios rep kind counted word bounded
    argumentWord argumentBound environmentWord code entry bx es forward cs ss lower upper atomicBelow
  obtain ⟨applySteps,out,applyBios,applyPost⟩ := applyMachine entryState entryPost
  have wholeBios : BiosExecution ((4*misses+15)+applySteps) st out semantic.world output.world events := by
    simpa only [List.nil_append] using bios_execution_append prefixBios applyBios
  exact ⟨misses,applySteps,out,wholeBios,bios_execution_steps wholeBios,
    apply_tail_apply_post_compose entryPost.frame applyPost upper,
    AssemblyLisp.CarFirst.Apply.resolve kind lookup recursiveApply⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_dispatch_runtime
#print axioms SectorLisp.X86.resolve_dispatch_bios
#print axioms SectorLisp.X86.apply_named_entry_bios
#print axioms SectorLisp.X86.apply_car_first_named_bios_of_apply
