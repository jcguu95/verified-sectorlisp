import SectorLisp.X86.BuiltinApplyFrame
import SectorLisp.X86.BinaryBuiltinEntry
import SectorLisp.X86.PairlisFirstCons

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem apply_cons_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) : ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem apply_cons_split {n m : Nat} {st out : State} (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixTrace,suffix⟩ := ih tail
      exact ⟨middle,.succ first prefixTrace,suffix⟩

private structure ApplyConsHeaderPost (semantic : AssemblyLisp.EvalState) (before out : State) (symbol : Nat) (arguments p : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 260
  argumentsWord : out.regs .si = encodePtr arguments
  firstWord : out.regs .di = encodePtr p
  operatorWord : out.regs .ax = encodePtr (.atom symbol)
  frame : ApplyTailFrame semantic semantic before out

private theorem apply_cons_header {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat} {arguments p tail : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (kind : AssemblyLisp.builtinKind symbol = .cons) (code : RuntimeCodeLoaded st) (entry : st.ip = 251) :
    ArchitectureCore.Steps 4 st (builtinHeader4 st) ∧ ApplyConsHeaderPost semantic st (builtinHeader4 st) symbol arguments p ∧
    (∀ actual, ArchitectureCore.Steps 4 st actual → actual = builtinHeader4 st) := by
  obtain ⟨lower,upper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have notAtom : symbol ≠ 50 := by omega
  have header := builtin_header_execution rep first word (by omega) argumentsWord code entry
  obtain ⟨trace,outRep,outCode,ip,pWord,pBound,frame,exactTrace⟩ := header
  exact ⟨trace,⟨outRep,outCode,by simpa [notAtom] using ip,
    (frame.registers .si (by decide)).trans argumentsWord,pWord,
    (frame.registers .ax (by decide)).trans word,builtin_header_apply_tail_frame outRep code⟩,exactTrace⟩

private theorem cons_kind_identity {symbol : Nat} (kind : AssemblyLisp.builtinKind symbol = .cons) : symbol = 42 := by
  obtain ⟨lower,upper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  by_cases equal : symbol = 42
  · exact equal
  · have eqKind : AssemblyLisp.builtinKind symbol = .eq :=
      (AssemblyLisp.builtin_dispatch_cases symbol).2.mpr ⟨by omega,upper⟩
    rw [eqKind] at kind
    cases kind

/-- The actual six Cons instructions allocate the two represented current
operand words and return the original Apply caller. The heap/cache/atomic
representation and every caller word follow from real stores and layout. -/
theorem apply_cons_cell_execution {semantic : AssemblyLisp.EvalState} {st : State} {p q : Ptr}
    (rep : EvalMemoryRep semantic st) (carWord : st.regs .di = encodePtr p) (cdrWord : st.regs .ax = encodePtr q)
    (pBound : PtrInHeap semantic.data.next p) (qBound : PtrInHeap semantic.data.next q)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 240) :
    ArchitectureCore.Steps 6 st (cons6 st) ∧
      ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st (cons6 st) (.cell semantic.data.next) ∧
      (∀ actual, ArchitectureCore.Steps 6 st actual →
        ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st actual (.cell semantic.data.next)) := by
  have layout := machineHeap_cons_layout rep.heap room cs ss bx lower upper
  have run := eval_cons_execution rep code entry layout room carWord cdrWord pBound qBound
  have outCode := (cons_runtime_loaded code (cons_space_of_layout layout)).2.2.2.2.2
  have post : ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st (cons6 st) (.cell semantic.data.next) := by
    refine ⟨run.2.1,outCode,run.2.2.1,by change semantic.data.next < semantic.data.next+1; omega,
      run.2.2.2,cons6_regs st .sp,cons6_regs st .bx,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · intro offset above bounded
      exact pairlis_cons_lower_word layout bounded
    · change semantic.data.next ≤ semantic.data.next+1
      omega
    · intro address old
      simp [AssemblyLisp.alloc,Lisp.alloc,write,Nat.ne_of_lt old]
  exact ⟨run.1,post,fun actual observed => by
    rw [ArchitectureCore.core_trace_exact (cons_runtime_steps code entry (cons_space_of_layout layout)) observed]
    exact post⟩

/-- The real eleven binary-argument instructions and six Cons instructions
form the full CONS builtin tail. The exact branch is derived from the semantic
CONS tag, current reads supply both operands, and all runs retain the caller. -/
theorem cons_builtin_tail_execution {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments p tail q rest : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .cons)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (pWord : st.regs .di = encodePtr p) (room : semantic.data.next+1 < 8192)
    (bx : st.regs .bx = 2) (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 260) :
    ∃ out : State, ArchitectureCore.Steps 17 st out ∧
      ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st out (.cell semantic.data.next) ∧
      (∀ actual, ArchitectureCore.Steps 17 st actual →
        ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st actual (.cell semantic.data.next)) := by
  obtain ⟨rangeLower,rangeUpper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have sameTag := cons_kind_identity kind
  have remaining : ∀ consEntry : State, BinaryBuiltinEntryPost semantic st consEntry symbol p q →
      ArchitectureCore.Steps 6 consEntry (cons6 consEntry) ∧
        ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st (cons6 consEntry) (.cell semantic.data.next) ∧
        (∀ actual, ArchitectureCore.Steps 6 consEntry actual →
          ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st actual (.cell semantic.data.next)) := by
    intro consEntry post
    have atCons : consEntry.ip = 240 := by rw [post.entry,sameTag]; rfl
    have consRun := apply_cons_cell_execution post.representation post.firstWord post.secondWord
      post.firstBound post.secondBound room (post.frame.bx.trans bx)
      ((congrFun post.frame.segments .cs).trans cs) ((congrFun post.frame.segments .ss).trans ss)
      (by rw [post.frame.stack]; exact lower) (by rw [post.frame.stack]; exact upper) post.code atCons
    exact ⟨consRun.1,apply_tail_apply_post_compose post.frame consRun.2.1 upper,
      fun actual observed => apply_tail_apply_post_compose post.frame (consRun.2.2 actual observed) upper⟩
  have prefixRun := binary_builtin_entry_execution rep first second word rangeLower rangeUpper argumentsWord pWord bx code entry
  have suffixRun := remaining (binaryBuiltinEntryRun st) prefixRun.2
  refine ⟨cons6 (binaryBuiltinEntryRun st),apply_cons_append prefixRun.1 suffixRun.1,suffixRun.2.1,?_⟩
  intro actual observed
  obtain ⟨consEntry,observedPrefix,observedSuffix⟩ := apply_cons_split (n := 11) (m := 6) observed
  have prefixPost := binary_builtin_entry_actual_post rep first second word rangeLower rangeUpper argumentsWord pWord bx code entry observedPrefix
  exact (remaining consEntry prefixPost).2.2 actual observedSuffix

/-- Complete real CONS Apply execution from334, including TEST/JNS, builtin
header and interval dispatch, both current argument reads, actual allocation
and caller RET. Its budget is23 and all admitted AF choices yield the exact
semantic allocation/full Apply post. There is no recursive machine hypothesis,
primitive output oracle or BIOS call premise in this base case. -/
theorem apply_cons_procedure_refines (effects : AssemblyLisp.PrimitiveEffects)
    {semantic : AssemblyLisp.EvalState} {st : State} {symbol : Nat}
    {arguments p tail q rest environment : Ptr}
    (rep : EvalMemoryRep semantic st) (first : AssemblyLisp.fetch semantic arguments = some (p,tail))
    (second : AssemblyLisp.fetch semantic tail = some (q,rest)) (kind : AssemblyLisp.builtinKind symbol = .cons)
    (word : st.regs .ax = encodePtr (.atom symbol)) (argumentsWord : st.regs .si = encodePtr arguments)
    (room : semantic.data.next+1 < 8192) (bx : st.regs .bx = 2)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (lower : 512 ≤ (st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1 < 32768)
    (code : RuntimeCodeLoaded st) (entry : st.ip = 334) :
    ∃ out : State, ArchitectureCore.Steps 23 st out ∧
      ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st out (.cell semantic.data.next) ∧
      AssemblyLisp.Apply effects semantic (.atom symbol) arguments environment
        (AssemblyLisp.alloc semantic p q) (.cell semantic.data.next) [] ∧
      (∀ actual, ArchitectureCore.Steps 23 st actual →
        ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st actual (.cell semantic.data.next)) := by
  obtain ⟨rangeLower,rangeUpper⟩ := builtin_binary_kind_bounds (Or.inr kind)
  have tailFromDispatch : ∀ auxiliary : Bool,
      ∃ out : State, ArchitectureCore.Steps 21 (applyDispatch auxiliary st) out ∧
        ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st out (.cell semantic.data.next) ∧
        (∀ actual, ArchitectureCore.Steps 21 (applyDispatch auxiliary st) actual →
          ApplyProcedurePost semantic (AssemblyLisp.alloc semantic p q) st actual (.cell semantic.data.next)) := by
    intro auxiliary
    have dispatch := apply_dispatch_tail_frame rep code auxiliary
    have control := apply_dispatch_frame auxiliary st
    have dispatchIp := apply_atom_dispatch_ip word (by omega) entry auxiliary
    have header := apply_cons_header dispatch.representation first ((congrFun control.registers .ax).trans word)
      ((congrFun control.registers .si).trans argumentsWord) kind dispatch.code dispatchIp
    have dispatchUpper : ((applyDispatch auxiliary st).regs .sp).toNat+1 < 32768 := by rw [dispatch.stack]; exact upper
    have tailUpper : ((builtinHeader4 (applyDispatch auxiliary st)).regs .sp).toNat+1 < 32768 := by rw [header.2.1.frame.stack]; exact dispatchUpper
    have tailLower : 512 ≤ ((builtinHeader4 (applyDispatch auxiliary st)).regs .sp).toNat := by
      rw [header.2.1.frame.stack,dispatch.stack]
      exact lower
    have tailCs := (congrFun header.2.1.frame.segments .cs).trans ((congrFun control.segments .cs).trans cs)
    have tailSs := (congrFun header.2.1.frame.segments .ss).trans ((congrFun control.segments .ss).trans ss)
    have tailBx := header.2.1.frame.bx.trans ((congrFun control.registers .bx).trans bx)
    obtain ⟨out,tailRun,tailPost,allTail⟩ := cons_builtin_tail_execution header.2.1.representation first second kind
      header.2.1.operatorWord header.2.1.argumentsWord header.2.1.firstWord room tailBx tailCs tailSs tailLower
      tailUpper header.2.1.code header.2.1.entry
    refine ⟨out,apply_cons_append header.1 tailRun,
      apply_tail_apply_post_compose dispatch (apply_tail_apply_post_compose header.2.1.frame tailPost dispatchUpper) upper,?_⟩
    intro actual observed
    obtain ⟨headerOut,observedHeader,observedTail⟩ := apply_cons_split (n := 4) (m := 17) observed
    have same := header.2.2 headerOut observedHeader
    subst headerOut
    exact apply_tail_apply_post_compose dispatch
      (apply_tail_apply_post_compose header.2.1.frame (allTail actual observedTail) dispatchUpper) upper
  obtain ⟨out,tailRun,post,allTail⟩ := tailFromDispatch false
  refine ⟨out,apply_cons_append (apply_dispatch_steps code entry false) tailRun,post,
    AssemblyLisp.Apply.cons kind first second,?_⟩
  intro actual observed
  obtain ⟨dispatchOut,observedDispatch,observedTail⟩ := apply_cons_split (n := 2) (m := 21) observed
  obtain ⟨auxiliary,same⟩ := apply_dispatch_actual code entry observedDispatch
  subst dispatchOut
  obtain ⟨_,_,_,allActualTail⟩ := tailFromDispatch auxiliary
  exact allActualTail actual observedTail

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_cons_cell_execution
#print axioms SectorLisp.X86.cons_builtin_tail_execution
#print axioms SectorLisp.X86.apply_cons_procedure_refines
