import SectorLispWasm.RepairedRawGcHeapCorrespondence
import SectorLispWasm.PrintCost

namespace SectorLisp.WasmBridge.RawGcBoundary.MixedPrint
open Wasm SlispCompiler.Wasm

/-- Only heap-cell reads are used by recursive PRINT; atomic fields are not
    added as roots or assumed fixed. This is a source heap fact, not a run. -/
def HeapFields {shape : Shape} (left right : Plan shape) (mark : Nat)
    (st target : AssemblyLisp.EvalState) : Prop :=
  ∀ address p q, st.data.heap address=some (p,q) →
    target.data.heap (relocate left right mark address)=
      some (mapPtr (relocate left right mark) p,mapPtr (relocate left right mark) q)

macro "print_transport_branches" fields:term : tactic => `(tactic| (
  next =>
    intro offset name registers found nonzero
    exact .atom found nonzero
  next =>
    intro address registers out requests cost child ih
    exact .cons ih
  next =>
    intro address head marker registers middle requests cost found child ih
    exact .proper ($fields address head (.atom 0) found) ih
  next =>
    intro address head tail marker registers middle out headRequests tailRequests headCost tailCost
      found headSource tailSource ihHead ihTail
    exact .cons ($fields address head (.cell tail) found) ihHead ihTail
  next =>
    intro address head tail marker registers middle tailOut headRequests tailRequests headCost tailCost
      found nonzero headSource tailSource ihHead ihTail
    exact .dotted ($fields address head (.atom tail) found) nonzero ihHead ihTail
))

/-- All original finite object/name/list PRINT branches keep exact raw
    registers, requests and cost under the actual node permutation. -/
theorem object_cost {shape : Shape} {left right : Plan shape} {mark : Nat}
    {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st target : AssemblyLisp.EvalState} (fields : HeapFields left right mark st target)
    {pointer : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintObjectCost context st names pointer registers out requests cost) :
    PrintObjectCost context target names (mapPtr (relocate left right mark) pointer)
      registers out requests cost := by
  refine PrintObjectCost.rec
    (motive_1:=fun pointer registers out requests cost _=>
      PrintObjectCost context target names (mapPtr (relocate left right mark) pointer) registers out requests cost)
    (motive_2:=fun address marker registers out requests cost _=>
      PrintListCost context target names (relocate left right mark address) marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  print_transport_branches fields

/-- Proper, cell-tail and dotted lists preserve their complete original
    PRINT observations and ticks across different actual allocation orders. -/
theorem list_cost {shape : Shape} {left right : Plan shape} {mark : Nat}
    {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st target : AssemblyLisp.EvalState} (fields : HeapFields left right mark st target)
    {address : Nat} {marker : X86.Byte} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintListCost context st names address marker registers out requests cost) :
    PrintListCost context target names (relocate left right mark address) marker registers out requests cost := by
  refine PrintListCost.rec
    (motive_1:=fun pointer registers out requests cost _=>
      PrintObjectCost context target names (mapPtr (relocate left right mark) pointer) registers out requests cost)
    (motive_2:=fun address marker registers out requests cost _=>
      PrintListCost context target names (relocate left right mark address) marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  print_transport_branches fields

/-- The original NIL/non-NIL argument marker and initial CR are preserved.
    Incoming registers are retained, rather than silently changing DX. -/
theorem arguments_cost {shape : Shape} {left right : Plan shape} {mark : Nat}
    {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st target : AssemblyLisp.EvalState} (fields : HeapFields left right mark st target)
    {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost context st names arguments first registers out requests cost) :
    PrintArgumentsCost context target names (mapPtr (relocate left right mark) arguments)
      (mapPtr (relocate left right mark) first) registers out requests cost := by
  cases source with
  | empty child => exact .empty (object_cost fields child)
  | nonempty nonzero child =>
    have different : mapPtr (relocate left right mark) arguments≠.atom 0 := by
      intro same
      exact nonzero (relocate_pointer_injective left right mark same)
    exact .nonempty different (object_cost fields child)

/-- Complete original PRINT retains EVERY allowed returned alias unchanged
    when heap frontiers and incoming DX agree. The returned alias is not
    asserted to equal its relocation; that is a separate caller duty. -/
theorem builtin_cost {shape : Shape} {left right : Plan shape} {mark : Nat}
    {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st target out : AssemblyLisp.EvalState} (fields : HeapFields left right mark st target)
    (count : target.data.next=st.data.next) (world : target.world=st.world)
    {arguments first environment result : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names st arguments first environment out result events cost) :
    ∃ targetOut, PrintBuiltinCost context names target (mapPtr (relocate left right mark) arguments)
      (mapPtr (relocate left right mark) first) environment targetOut result events cost ∧
      targetOut.world=out.world ∧ targetOut.data=target.data ∧
      targetOut.atomicFields=target.atomicFields ∧ targetOut.cache=target.cache := by
  obtain ⟨registers,requests,printed,returned,live,rfl,eventEq⟩:=source
  refine ⟨AssemblyPrinter.printedState target requests,
    ⟨registers,requests,arguments_cost fields printed,returned,?_,rfl,eventEq⟩,?_,rfl,rfl,rfl⟩
  · simpa only [count] using live
  · simp only [AssemblyPrinter.printedState,world]

/-- The node permutation preserves the original PRINT result's liveness
    at the common compacted frontier, without a sixteen-bit heap restriction. -/
theorem alias_live {shape : Shape} (left right : Plan shape) (mark : Nat) {result : Ptr}
    (live : X86.PtrInHeap (mark+shape.cells) result) :
    X86.PtrInHeap (mark+shape.cells) (mapPtr (relocate left right mark) result) := by
  cases result with
  | atom symbol => exact live
  | cell address =>
    change address<mark+shape.cells at live
    change relocate left right mark address<mark+shape.cells
    by_cases old : address<mark
    · rw [relocate_outside left right mark address (Or.inl old)]
      exact live
    · have index:=plan_index_bounds left mark address (by omega) live
      have target:=plan_address_bounds right mark (left.index mark address) index
      rw [relocate,ite_eq_left (show mark≤address ∧ address<mark+shape.cells by omega)]
      exact target.2

/-- At the same actual PRINT return registers, a relocated alias is allowed
    exactly when its original sixteen-bit encoding agrees. Width alone does
    not prove this condition or typed pointer identity. -/
theorem alias_registers_iff {shape : Shape} (left right : Plan shape) (mark : Nat)
    {result : Ptr} {registers : AssemblyPrinter.PrintRegisters}
    (returned : registers.ax=X86.encodePtr result) (live : X86.PtrInHeap (mark+shape.cells) result) :
    (registers.ax=X86.encodePtr (mapPtr (relocate left right mark) result) ∧
      X86.PtrInHeap (mark+shape.cells) (mapPtr (relocate left right mark) result)) ↔
      X86.encodePtr (mapPtr (relocate left right mark) result)=X86.encodePtr result := by
  constructor
  · intro target
    exact target.1.symm.trans returned
  · intro encoded
    exact ⟨returned.trans encoded.symm,alias_live left right mark live⟩

/-- The complete original PRINT can return the relocated alias under the
    exact raw-register encoding duty. All other original aliases are retained
    by builtin_cost; this conditional entry does not remove their outcomes. -/
theorem builtin_mapped_alias {shape : Shape} {left right : Plan shape} {mark : Nat}
    {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {st target out : AssemblyLisp.EvalState} (fields : HeapFields left right mark st target)
    (count : target.data.next=st.data.next) (frontier : st.data.next=mark+shape.cells)
    (world : target.world=st.world) {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names st arguments first environment out result events cost)
    (aliasAgreement : X86.encodePtr (mapPtr (relocate left right mark) result)=X86.encodePtr result) :
    ∃ targetOut, PrintBuiltinCost context names target (mapPtr (relocate left right mark) arguments)
      (mapPtr (relocate left right mark) first) environment targetOut
      (mapPtr (relocate left right mark) result) events cost ∧
      targetOut.world=out.world ∧ targetOut.data=target.data ∧
      targetOut.atomicFields=target.atomicFields ∧ targetOut.cache=target.cache := by
  obtain ⟨registers,requests,printed,returned,live,rfl,eventEq⟩:=source
  have targetLive:=alias_live left right mark (by simpa only [frontier] using live)
  refine ⟨AssemblyPrinter.printedState target requests,
    ⟨registers,requests,arguments_cost fields printed,returned.trans aliasAgreement.symm,?_,rfl,eventEq⟩,?_,rfl,rfl,rfl⟩
  · simpa only [count,frontier] using targetLive
  · simp only [AssemblyPrinter.printedState,world]

/-- Any two genuine original mixed-GC outcomes support complete original
    recursive PRINT transport with the same chosen alias, cost and ordered
    output. Old-prefix closure and an old environment derive the heap/DX
    duties; no target PRINT or future machine run is assumed. -/
theorem mixed_gc_builtin {src leftHeap rightHeap : Heap} {mark base leftNext rightNext : Nat}
    {pointer leftRoot rightRoot : Ptr}
    (leftGc : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (rightGc : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    {st out : AssemblyLisp.EvalState} {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {arguments first environment result : Ptr} (oldEnvironment : OldPtr mark environment)
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names (AssemblyLisp.collect st leftHeap leftNext)
      arguments first environment out result events cost) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧ LaidOut mark rightHeap mark rightRoot rightPlan ∧
      ∃ targetOut, PrintBuiltinCost context names (AssemblyLisp.collect st rightHeap rightNext)
        (mapPtr (relocate leftPlan rightPlan mark) arguments) (mapPtr (relocate leftPlan rightPlan mark) first)
        (mapPtr (relocate leftPlan rightPlan mark) environment) targetOut result events cost ∧
        targetOut.world=out.world ∧ targetOut.data.heap=rightHeap ∧ targetOut.data.next=rightNext ∧
        targetOut.atomicFields=st.atomicFields ∧ targetOut.cache=st.cache := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩:=
    heap_collect_closed_field_bijection leftGc rightGc order closed
  have heapFields : HeapFields leftPlan rightPlan mark (AssemblyLisp.collect st leftHeap leftNext)
      (AssemblyLisp.collect st rightHeap rightNext) := fun address p q found=>(fields address p q).mp found
  obtain ⟨targetOut,printed,world,data,atomic,cache⟩:=builtin_cost heapFields
    (show rightNext=leftNext by omega) rfl source
  rw [←relocate_old_pointer leftPlan rightPlan mark oldEnvironment] at printed
  exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,targetOut,
    printed,world,congrArg Lisp.State.heap data,congrArg Lisp.State.next data,atomic,cache⟩

/-- Arbitrary original incoming DX and every returned alias are preserved
    across two actual mixed-GC heaps without an old-environment premise.
    The environment operand is kept unchanged here; transporting it is the
    separate old-environment entry above, not an unproved register equality. -/
theorem mixed_gc_builtin_same_dx {src leftHeap rightHeap : Heap} {mark base leftNext rightNext : Nat}
    {pointer leftRoot rightRoot : Ptr}
    (leftGc : C.HeapCollect mark src base pointer leftHeap leftNext leftRoot)
    (rightGc : C.HeapCollect mark src base pointer rightHeap rightNext rightRoot)
    (order : mark≤base) (closed : OldClosed src mark)
    {st out : AssemblyLisp.EvalState} {context : AssemblyPrinter.PrintContext} {names : X86.SymbolNames}
    {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names (AssemblyLisp.collect st leftHeap leftNext)
      arguments first environment out result events cost) :
    ∃ shape, ∃ leftPlan rightPlan : Plan shape,
      leftNext=mark+shape.cells ∧ rightNext=mark+shape.cells ∧
      LaidOut mark leftHeap mark leftRoot leftPlan ∧ LaidOut mark rightHeap mark rightRoot rightPlan ∧
      ∃ targetOut, PrintBuiltinCost context names (AssemblyLisp.collect st rightHeap rightNext)
        (mapPtr (relocate leftPlan rightPlan mark) arguments) (mapPtr (relocate leftPlan rightPlan mark) first)
        environment targetOut result events cost ∧
        targetOut.world=out.world ∧ targetOut.data.heap=rightHeap ∧ targetOut.data.next=rightNext ∧
        targetOut.atomicFields=st.atomicFields ∧ targetOut.cache=st.cache := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,fields⟩:=
    heap_collect_closed_field_bijection leftGc rightGc order closed
  have heapFields : HeapFields leftPlan rightPlan mark (AssemblyLisp.collect st leftHeap leftNext)
      (AssemblyLisp.collect st rightHeap rightNext) := fun address p q found=>(fields address p q).mp found
  obtain ⟨targetOut,printed,world,data,atomic,cache⟩:=builtin_cost heapFields
    (show rightNext=leftNext by omega) rfl source
  exact ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,targetOut,
    printed,world,congrArg Lisp.State.heap data,congrArg Lisp.State.next data,atomic,cache⟩

end SectorLisp.WasmBridge.RawGcBoundary.MixedPrint
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.object_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.list_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.arguments_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.builtin_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.mixed_gc_builtin
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.alias_live
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.alias_registers_iff
#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.builtin_mapped_alias

#print axioms SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.mixed_gc_builtin_same_dx
