import SectorLispWasm.PrintDottedCase

namespace SectorLisp.WasmBridge
open Wasm

/- Both recursors are the existing mutual source induction principles. Their
induction hypotheses supply every actual child-run premise; no machine
execution/correctness hypothesis is added to either public theorem. -/

/-- Every finite original PrintObject derivation has a uniform actual native object34 execution. -/
theorem print_object_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (p : Ptr) (registers out : AssemblyPrinter.PrintRegisters) (requests : List X86.TeletypeRequest)
    (source : AssemblyPrinter.PrintObject browserPrintContext semantic names p registers out requests) :
    ∃ cost, PrintSimulation env b semantic.data.next m (objectPrintCode p registers) out requests cost := by
  refine AssemblyPrinter.PrintObject.rec
    (motive_1 := fun p registers out requests _ =>
      ∃ cost, PrintSimulation env b semantic.data.next m (objectPrintCode p registers) out requests cost)
    (motive_2 := fun index marker registers out requests _ =>
      ∃ cost, PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out requests cost)
    ?_ ?_ ?_ ?_ ?_ source

  · intro offset name registers lookup nonzero
    exact ⟨name.length+2,print_atom_simulation env b semantic names m memory offset registers name lookup nonzero⟩
  · intro index registers out requests child ih
    obtain ⟨cost,sim⟩ := ih
    exact ⟨cost+1,print_object_cell_simulation env b semantic names m memory index registers out requests cost
      (memory.list_allocated child) sim⟩
  · intro index head marker registers middle headRequests found headSource ih
    obtain ⟨headCost,headSim⟩ := ih
    exact ⟨headCost+1,print_proper_simulation env b semantic names m memory index head marker registers middle
      headRequests headCost found headSim⟩
  · intro index head tailIndex marker registers middle out headRequests tailRequests found headSource tailSource ihHead ihTail
    obtain ⟨headCost,headSim⟩ := ihHead
    obtain ⟨tailCost,tailSim⟩ := ihTail
    exact ⟨headCost+tailCost+1,print_cons_simulation env b semantic names m memory index tailIndex head marker registers middle out
      headRequests tailRequests headCost tailCost found (memory.list_allocated tailSource) headSim tailSim⟩
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests found nonzero headSource tailSource ihHead ihTail
    obtain ⟨headCost,headSim⟩ := ihHead
    obtain ⟨tailCost,tailSim⟩ := ihTail
    exact ⟨headCost+tailCost+1,print_dotted_simulation env b semantic names m memory index tailOffset head marker registers middle tailOut
      headRequests tailRequests headCost tailCost found (memory.atom_bound tailSource) nonzero headSim tailSim⟩

/-- Every finite original PrintList derivation has a uniform actual native list35 execution. -/
theorem print_list_simulation (env : ListRuntime) (b : HostBindings) (semantic : AssemblyLisp.EvalState)
    (names : X86.SymbolNames) (m : Memory) (memory : PrintMemory semantic names m)
    (index : Nat) (marker : X86.Byte) (registers out : AssemblyPrinter.PrintRegisters) (requests : List X86.TeletypeRequest)
    (source : AssemblyPrinter.PrintList browserPrintContext semantic names index marker registers out requests) :
    ∃ cost, PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out requests cost := by
  refine AssemblyPrinter.PrintList.rec
    (motive_1 := fun p registers out requests _ =>
      ∃ cost, PrintSimulation env b semantic.data.next m (objectPrintCode p registers) out requests cost)
    (motive_2 := fun index marker registers out requests _ =>
      ∃ cost, PrintSimulation env b semantic.data.next m (listPrintCode index marker registers) out requests cost)
    ?_ ?_ ?_ ?_ ?_ source

  · intro offset name registers lookup nonzero
    exact ⟨name.length+2,print_atom_simulation env b semantic names m memory offset registers name lookup nonzero⟩
  · intro index registers out requests child ih
    obtain ⟨cost,sim⟩ := ih
    exact ⟨cost+1,print_object_cell_simulation env b semantic names m memory index registers out requests cost
      (memory.list_allocated child) sim⟩
  · intro index head marker registers middle headRequests found headSource ih
    obtain ⟨headCost,headSim⟩ := ih
    exact ⟨headCost+1,print_proper_simulation env b semantic names m memory index head marker registers middle
      headRequests headCost found headSim⟩
  · intro index head tailIndex marker registers middle out headRequests tailRequests found headSource tailSource ihHead ihTail
    obtain ⟨headCost,headSim⟩ := ihHead
    obtain ⟨tailCost,tailSim⟩ := ihTail
    exact ⟨headCost+tailCost+1,print_cons_simulation env b semantic names m memory index tailIndex head marker registers middle out
      headRequests tailRequests headCost tailCost found (memory.list_allocated tailSource) headSim tailSim⟩
  · intro index head tailOffset marker registers middle tailOut headRequests tailRequests found nonzero headSource tailSource ihHead ihTail
    obtain ⟨headCost,headSim⟩ := ihHead
    obtain ⟨tailCost,tailSim⟩ := ihTail
    exact ⟨headCost+tailCost+1,print_dotted_simulation env b semantic names m memory index tailOffset head marker registers middle tailOut
      headRequests tailRequests headCost tailCost found (memory.atom_bound tailSource) nonzero headSim tailSim⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.print_object_simulation
#print axioms SectorLisp.WasmBridge.print_list_simulation
