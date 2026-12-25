import SectorLispWasm.RepairedBindingHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.SourceHeap
open Wasm SlispCompiler.Wasm

/-- Original finite Pairlis supplies its own cost and allocation-history
postconditions alongside the complete current native14 simulation. Every actual
recursive call and both ordered writes are constructed by the existing runtime
proof. Source output heap/tree invariants and child machine runs are not inputs.
The simulation retains its explicit physical representation and fuel/space duties. -/
theorem pairlis_simulation_with_heap (env : AssocRuntime) (bounds : ScanBounds)
    {st out : Lisp.State} {parameters arguments environment result : Ptr}
    (source : AssemblyLisp.Pairlis st parameters arguments environment out result)
    (valid : HeapInvariant st.heap st.next) (live : OldPtr st.next environment) :
    ∃ cost,PairlisCost st parameters arguments environment out result cost ∧
      PairlisSimulation env bounds st parameters arguments environment out result cost ∧
      HeapInvariant out.heap out.next ∧ OldPtr out.next result ∧
      Extends st.heap out.heap ∧ st.next≤out.next ∧ ∃ v,Represents out.heap result v := by
  obtain ⟨cost,budget⟩:=pairlis_cost_exists source
  obtain ⟨after,rootLive,extension,order,represented⟩:=pairlis_represents source valid live
  exact ⟨cost,budget,pairlis_cost_simulation env bounds budget,after,rootLive,extension,order,represented⟩

/-- The source-cost branch used in anonymous Apply obtains the same finite,
proper environment without a post-Pairlis tree or heap-shape premise. -/
theorem costed_pairlis_heap {st out : Lisp.State} {parameters arguments environment result : Ptr}
    {cost : Nat} (source : PairlisCost st parameters arguments environment out result cost)
    (valid : HeapInvariant st.heap st.next) (live : OldPtr st.next environment) :
    HeapInvariant out.heap out.next ∧ OldPtr out.next result ∧
      Extends st.heap out.heap ∧ st.next≤out.next ∧ ∃ v,Represents out.heap result v :=
  pairlis_represents (pairlis_cost_erases source) valid live

end SectorLisp.WasmBridge.RepairedReader.SourceHeap

#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_simulation_with_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.SourceHeap.costed_pairlis_heap
