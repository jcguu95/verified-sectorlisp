import SectorLispWasm.RepairedPairedEvaluationSimulation
import SectorLispWasm.PrintCost
import SectorLispWasm.RepairedRawPrintWordSimulation

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

macro "paired_print_branches" paired:term : tactic => `(tactic| (
  next =>
    intro offset name registers found nonzero
    exact .atom found nonzero
  next =>
    intro address registers out requests cost child ih
    exact .cons ih
  next =>
    intro address head marker registers middle requests cost found child ih
    exact .proper (($paired).fields address head (.atom 0) |>.mp found) ih
  next =>
    intro address head tail marker registers middle out headRequests tailRequests headCost tailCost
      found headSource tailSource ihHead ihTail
    exact .cons (($paired).fields address head (.cell tail) |>.mp found) ihHead ihTail
  next =>
    intro address head tail marker registers middle tailOut headRequests tailRequests headCost tailCost
      found nonzero headSource tailSource ihHead ihTail
    exact .dotted (($paired).fields address head (.atom tail) |>.mp found) nonzero ihHead ihTail
))

/-- All original finite object/name/list PRINT rules transport through the SAME
arbitrary current heap pairing used by evaluator recursion. Incoming registers,
requests and exact tick cost are retained; no target source/run is supplied. -/
theorem paired_print_object_cost {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {pointer : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintObjectCost context left names pointer registers out requests cost) :
    PrintObjectCost context right names (mapPtr sigma pointer) registers out requests cost := by
  refine PrintObjectCost.rec
    (motive_1:=fun pointer registers out requests cost _=>
      PrintObjectCost context right names (mapPtr sigma pointer) registers out requests cost)
    (motive_2:=fun address marker registers out requests cost _=>
      PrintListCost context right names (sigma address) marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  paired_print_branches paired

/-- Proper, cell-tail and dotted PRINT rules retain exact registers/requests/cost
under an arbitrary current heap pairing, without restricting either GC order. -/
theorem paired_print_list_cost {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {address : Nat} {marker : X86.Byte}
    {registers out : AssemblyPrinter.PrintRegisters} {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintListCost context left names address marker registers out requests cost) :
    PrintListCost context right names (sigma address) marker registers out requests cost := by
  refine PrintListCost.rec
    (motive_1:=fun pointer registers out requests cost _=>
      PrintObjectCost context right names (mapPtr sigma pointer) registers out requests cost)
    (motive_2:=fun address marker registers out requests cost _=>
      PrintListCost context right names (sigma address) marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  paired_print_branches paired

/-- The original NIL/non-NIL marker and initial CR remain explicit under the
same heap pairing, keeping raw registers rather than assuming DX invariance. -/
theorem paired_print_arguments_cost {left right : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost context left names arguments first registers out requests cost) :
    PrintArgumentsCost context right names (mapPtr sigma arguments) (mapPtr sigma first) registers out requests cost := by
  cases source with
  | empty child => exact .empty (paired_print_object_cost paired child)
  | nonempty different child =>
    have mapped : mapPtr sigma arguments≠.atom 0 := by
      cases arguments with
      | atom symbol => simpa only [mapPtr,Ptr.atom.injEq] using different
      | cell address => intro impossible;cases impossible
    exact .nonempty mapped (paired_print_object_cost paired child)

/-- Every original returned alias is retained literally in the transported
PRINT source, with the exact requests/cost/state. Only incoming encoded DX
agreement is explicit. No typed identity or width of a mapped alias is claimed. -/
theorem paired_print_builtin_alias {left right out : AssemblyLisp.EvalState} {sigma : Nat → Nat}
    (paired : HeapPairing left.data right.data sigma) {context : AssemblyPrinter.PrintContext}
    {names : X86.SymbolNames} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : PrintBuiltinCost context names left arguments first environment out result events cost)
    (registerAgreement : X86.encodePtr (mapPtr sigma environment)=X86.encodePtr environment) :
    ∃ requests, out=AssemblyPrinter.printedState left requests ∧
      PrintBuiltinCost context names right (mapPtr sigma arguments) (mapPtr sigma first) (mapPtr sigma environment)
        (AssemblyPrinter.printedState right requests) result events cost := by
  obtain ⟨registers,requests,child,returned,live,outEq,eventEq⟩:=source
  refine ⟨requests,outEq,registers,requests,?_,returned,?_,rfl,eventEq⟩
  · rw [registerAgreement]
    exact paired_print_arguments_cost paired child
  · simpa only [←paired.nextEq] using live

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_object_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_list_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_arguments_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_print_builtin_alias
