import SectorLispWasm.ReadCostProperties

namespace SectorLisp.WasmBridge.ReadAtomicFrame
open X86 AssemblyReader

/-- An explicit change of the original reader's frozen atomic-field map.
    READ never fetches this map; no equality of different maps is asserted. -/
def withFields (fields : Nat → Option Cell) (st : ReaderState) : ReaderState :=
  {st with eval:={st.eval with atomicFields:=fields}}

theorem scan_fields (context : ReaderContext) (fields : Nat → Option Cell)
    (st : ReaderState) (result : TokenScanResult) :
    scanState context (withFields fields st) result=withFields fields (scanState context st result) := by
  rfl

theorem intern_fields (fields : Nat → Option Cell) (st : ReaderState) (token : List Byte) :
    internState (withFields fields st) token=withFields fields (internState st token) := by
  rfl

theorem alloc_fields (fields : Nat → Option Cell) (st : ReaderState) (head tail : Ptr) :
    allocState (withFields fields st) head tail=withFields fields (allocState st head tail) := by
  rfl

/-- Every ORIGINAL READ cost derivation can be transported as a proof to an
    arbitrary fixed atomic-field map and otherwise identical states, pointer,
    cost and ordered BIOS events. This maps source constructors only; it neither
    runs an experiment nor identifies original Eval with a refreshed-field Eval. -/
theorem read_cost_fields (context : ReaderContext) (fields : Nat → Option Cell)
    {st out : ReaderState} {pointer : Ptr} {events : List BiosEvent} {cost : Nat}
    (source : ReadCost context st out pointer events cost) :
    ReadCost context (withFields fields st) (withFields fields out) pointer events cost := by
  refine ReadCost.rec
    (motive_1:=fun st out pointer events cost _=>
      ReadCost context (withFields fields st) (withFields fields out) pointer events cost)
    (motive_2:=fun token st out pointer events cost _=>
      ReadObjectCost context token (withFields fields st) (withFields fields out) pointer events cost)
    (motive_3:=fun st out pointer events cost _=>
      ReadListCost context (withFields fields st) (withFields fields out) pointer events cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out pointer events cost scanned child ih
    exact ReadCost.token scanned (by rw [scan_fields];exact ih)
  · intro st token different nonempty
    rw [←intern_fields]
    exact ReadObjectCost.atom different nonempty
  · intro st out pointer events cost child ih
    exact ReadObjectCost.opening ih
  · intro st result scanned closing
    rw [←scan_fields]
    exact ReadListCost.nil scanned closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost
      scanned closing headSource tailSource headIH tailIH
    rw [←alloc_fields]
    exact ReadListCost.cons scanned closing (by rw [scan_fields];exact headIH) tailIH

end SectorLisp.WasmBridge.ReadAtomicFrame
#print axioms SectorLisp.WasmBridge.ReadAtomicFrame.scan_fields
#print axioms SectorLisp.WasmBridge.ReadAtomicFrame.intern_fields
#print axioms SectorLisp.WasmBridge.ReadAtomicFrame.alloc_fields
#print axioms SectorLisp.WasmBridge.ReadAtomicFrame.read_cost_fields
