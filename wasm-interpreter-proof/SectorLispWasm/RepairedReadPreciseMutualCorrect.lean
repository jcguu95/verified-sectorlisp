import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadPreciseConsSimulation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Mutual source induction constructs every native object29/list30 recursive execution.
Only the source cost derivation and uniform concrete runtime/resource contract remain;
there is no child-run, callee-correctness or future-machine-state assumption. -/
theorem read_precise_object_cost_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr}
    {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadObjectCost browserReaderContext token st out value events cost) :
    PreciseReadObjectSimulation env bounds b token st out value events cost := by
  refine ReadObjectCost.rec
    (motive_1:=fun _ _ _ _ _ _=>True)
    (motive_2:=fun token st out value events cost _=>PreciseReadObjectSimulation env bounds b token st out value events cost)
    (motive_3:=fun st out value events cost _=>PreciseReadListSimulation env bounds b st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih; trivial
  · intro st token opening nonempty
    exact read_precise_atom_simulation env bounds b st token opening nonempty
  · intro st out value events cost child ih
    exact read_precise_opening_simulation env bounds b st out value events cost ih
  · intro st result parsed closing
    exact read_precise_nil_simulation env bounds b st result parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact read_precise_cons_simulation env bounds b st result headState tailState head tail headEvents tailEvents
      headCost tailCost parsed closing headSource tailSource ihHead ihTail

/-- The other projection of the same mutual induction covers every native list30 branch. -/
theorem read_precise_list_cost_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadListCost browserReaderContext st out value events cost) :
    PreciseReadListSimulation env bounds b st out value events cost := by
  refine ReadListCost.rec
    (motive_1:=fun _ _ _ _ _ _=>True)
    (motive_2:=fun token st out value events cost _=>PreciseReadObjectSimulation env bounds b token st out value events cost)
    (motive_3:=fun st out value events cost _=>PreciseReadListSimulation env bounds b st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih; trivial
  · intro st token opening nonempty
    exact read_precise_atom_simulation env bounds b st token opening nonempty
  · intro st out value events cost child ih
    exact read_precise_opening_simulation env bounds b st out value events cost ih
  · intro st result parsed closing
    exact read_precise_nil_simulation env bounds b st result parsed closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact read_precise_cons_simulation env bounds b st result headState tailState head tail headEvents tailEvents
      headCost tailCost parsed closing headSource tailSource ihHead ihTail

/-- Every finite original object-reader derivation has a finite resource budget whose
uniform simulation realizes the exact original value, state, heap and ordered observations. -/
theorem read_precise_object_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadObject browserReaderContext token st out value events) :
    ∃ cost, ReadObjectCost browserReaderContext token st out value events cost ∧
      PreciseReadObjectSimulation env bounds b token st out value events cost := by
  obtain ⟨cost,budget⟩:=read_object_cost_exists browserReaderContext source
  exact ⟨cost,budget,read_precise_object_cost_simulation env bounds b budget⟩

/-- Every finite original list-reader derivation is realized by actual native list30 execution
under the explicit representation and sufficient finite resources; all recursive duties are discharged. -/
theorem read_precise_list_simulation (env : ReadRuntime) (bounds : ScanBounds) (b : HostBindings)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadList browserReaderContext st out value events) :
    ∃ cost, ReadListCost browserReaderContext st out value events cost ∧
      PreciseReadListSimulation env bounds b st out value events cost := by
  obtain ⟨cost,budget⟩:=read_list_cost_exists browserReaderContext source
  exact ⟨cost,budget,read_precise_list_cost_simulation env bounds b budget⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_object_cost_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_list_cost_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_object_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.read_precise_list_simulation
