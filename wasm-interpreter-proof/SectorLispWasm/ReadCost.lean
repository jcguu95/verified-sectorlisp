import SectorLispWasm.ReadListConsPrefix

namespace SectorLisp.WasmBridge
open Wasm

/- Source-only finite cost certificates. The costs count the actual runtime tick calls:
scan consumes one tick per key, object/list entries one tick, and cons allocation one tick.
These relations contain no machine run or callee-correctness premise. -/
mutual
  inductive ReadCost (context : AssemblyReader.ReaderContext) :
      AssemblyReader.ReaderState → AssemblyReader.ReaderState → Ptr → List X86.BiosEvent → Nat → Prop where
    | token {st result out value events cost} :
        X86.scanToken st.pending [] st.eval.world.keys=some result →
        ReadObjectCost context result.token (AssemblyReader.scanState context st result) out value events cost →
        ReadCost context st out value (AssemblyReader.scanEvents context st result++events) (result.consumed+cost)

  inductive ReadObjectCost (context : AssemblyReader.ReaderContext) :
      List X86.Byte → AssemblyReader.ReaderState → AssemblyReader.ReaderState → Ptr → List X86.BiosEvent → Nat → Prop where
    | atom {st token} : token≠[BitVec.ofNat 8 40] → token≠[] →
        ReadObjectCost context token st (AssemblyReader.internState st token)
          (.atom (X86.internName token st.records st.finish).symbol) [] 1
    | opening {st out value events cost} : ReadListCost context st out value events cost →
        ReadObjectCost context [BitVec.ofNat 8 40] st out value events (1+cost)

  inductive ReadListCost (context : AssemblyReader.ReaderContext) :
      AssemblyReader.ReaderState → AssemblyReader.ReaderState → Ptr → List X86.BiosEvent → Nat → Prop where
    | nil {st result} :
        X86.scanToken st.pending [] st.eval.world.keys=some result → result.token=[BitVec.ofNat 8 41] →
        ReadListCost context st (AssemblyReader.scanState context st result) (.atom 0)
          (AssemblyReader.scanEvents context st result) (1+result.consumed)
    | cons {st result headState tailState head tail headEvents tailEvents headCost tailCost} :
        X86.scanToken st.pending [] st.eval.world.keys=some result → result.token≠[BitVec.ofNat 8 41] →
        ReadObjectCost context result.token (AssemblyReader.scanState context st result) headState head headEvents headCost →
        ReadListCost context headState tailState tail tailEvents tailCost →
        ReadListCost context st (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next)
          (AssemblyReader.scanEvents context st result++headEvents++tailEvents) (2+result.consumed+headCost+tailCost)
end

/-- Every finite original READ derivation supplies a source-only finite tick budget. -/
theorem read_cost_exists (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.Read context st out value events) : ∃ cost, ReadCost context st out value events cost := by
  refine AssemblyReader.Read.rec
    (motive_1:=fun st out value events _=>∃cost,ReadCost context st out value events cost)
    (motive_2:=fun token st out value events _=>∃cost,ReadObjectCost context token st out value events cost)
    (motive_3:=fun st out value events _=>∃cost,ReadListCost context st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨result.consumed+cost,.token parsed budget⟩
  · intro st token different nonempty; exact ⟨1,.atom different nonempty⟩
  · intro st out value events child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨1+cost,.opening budget⟩
  · intro st result parsed closing; exact ⟨1+result.consumed,.nil parsed closing⟩
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨2+result.consumed+headCost+tailCost,.cons parsed closing headBudget tailBudget⟩

/-- Every finite original object-reader derivation supplies the same cost certificate. -/
theorem read_object_cost_exists (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadObject context token st out value events) :
    ∃ cost, ReadObjectCost context token st out value events cost := by
  refine AssemblyReader.ReadObject.rec
    (motive_1:=fun st out value events _=>∃cost,ReadCost context st out value events cost)
    (motive_2:=fun token st out value events _=>∃cost,ReadObjectCost context token st out value events cost)
    (motive_3:=fun st out value events _=>∃cost,ReadListCost context st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨result.consumed+cost,.token parsed budget⟩
  · intro st token different nonempty; exact ⟨1,.atom different nonempty⟩
  · intro st out value events child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨1+cost,.opening budget⟩
  · intro st result parsed closing; exact ⟨1+result.consumed,.nil parsed closing⟩
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨2+result.consumed+headCost+tailCost,.cons parsed closing headBudget tailBudget⟩

/-- Every finite original list-reader derivation supplies the same cost certificate. -/
theorem read_list_cost_exists (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadList context st out value events) : ∃ cost, ReadListCost context st out value events cost := by
  refine AssemblyReader.ReadList.rec
    (motive_1:=fun st out value events _=>∃cost,ReadCost context st out value events cost)
    (motive_2:=fun token st out value events _=>∃cost,ReadObjectCost context token st out value events cost)
    (motive_3:=fun st out value events _=>∃cost,ReadListCost context st out value events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events parsed child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨result.consumed+cost,.token parsed budget⟩
  · intro st token different nonempty; exact ⟨1,.atom different nonempty⟩
  · intro st out value events child ih
    obtain ⟨cost,budget⟩:=ih; exact ⟨1+cost,.opening budget⟩
  · intro st result parsed closing; exact ⟨1+result.consumed,.nil parsed closing⟩
  · intro st result headState tailState head tail headEvents tailEvents parsed closing headSource tailSource ihHead ihTail
    obtain ⟨headCost,headBudget⟩:=ihHead; obtain ⟨tailCost,tailBudget⟩:=ihTail
    exact ⟨2+result.consumed+headCost+tailCost,.cons parsed closing headBudget tailBudget⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.read_cost_exists
#print axioms SectorLisp.WasmBridge.read_object_cost_exists
#print axioms SectorLisp.WasmBridge.read_list_cost_exists
