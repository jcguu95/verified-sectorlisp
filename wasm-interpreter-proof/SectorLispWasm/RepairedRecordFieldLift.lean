import SectorLispWasm.RepairedRawNamedSourceCost

namespace SectorLisp.WasmBridge.FieldLift
open RepairedReader

/-- Replace only the atomic view with the actual bytes of this carried boundary. -/
def state (names : SourceNames) (st : AssemblyLisp.EvalState) : AssemblyLisp.EvalState :=
  {st with atomicFields:=rawFields (recordByte names.records)}

def reader (fields : Nat → Option Cell) (st : AssemblyReader.ReaderState) : AssemblyReader.ReaderState :=
  {st with eval:={st.eval with atomicFields:=fields}}

/-- Metadata obligations are retained. This explicit stability duty says they
    tolerate replacing the atomic view while retaining all other source data;
    arbitrary metadata predicates are not assumed to have this property. -/
structure StableMetadata (metadata : PrimitiveSourceMetadata) : Prop where
  read : ∀ st input fields, metadata.readerBoundary st input →
    metadata.readerBoundary {st with atomicFields:=fields} (reader fields input)
  print : ∀ st names fields, metadata.printerNames st names →
    metadata.printerNames {st with atomicFields:=fields} names

/-- Every defined original partial-field fetch is retained by the actual raw
    view at the same carried boundary. Heap fields retain exact identity. -/
theorem fetch {st : AssemblyLisp.EvalState} {names : SourceNames} {pointer p q : Ptr}
    (coherent : st.atomicFields=AssemblyReader.recordAtomicFields names.records)
    (found : AssemblyLisp.fetch st pointer=some (p,q)) :
    AssemblyLisp.fetch (state names st) pointer=some (p,q) := by
  cases pointer with
  | cell address => exact found
  | atom symbol =>
    change st.atomicFields symbol=some (p,q) at found
    rw [coherent,source_record_fields] at found
    exact raw_fields_extends_atoms found

/-- All finite READ/object/list rules are parametric in the initial atomic
    view. The same scan, interning, cells, pointers, cost and ordered events run. -/
theorem read_cost {context : AssemblyReader.ReaderContext} {st out : AssemblyReader.ReaderState}
    {pointer : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost context st out pointer events cost) (fields : Nat → Option Cell) :
    ReadCost context (reader fields st) (reader fields out) pointer events cost := by
  refine ReadCost.rec
    (motive_1:=fun st out pointer events cost _=>∀ fields,ReadCost context (reader fields st) (reader fields out) pointer events cost)
    (motive_2:=fun token st out pointer events cost _=>∀ fields,ReadObjectCost context token (reader fields st) (reader fields out) pointer events cost)
    (motive_3:=fun st out pointer events cost _=>∀ fields,ReadListCost context (reader fields st) (reader fields out) pointer events cost)
    ?_ ?_ ?_ ?_ ?_ source fields
  · intro st result out pointer events cost scanned child ih fields
    exact .token scanned (ih fields)
  · intro st token different nonempty fields
    exact .atom different nonempty
  · intro st out pointer events cost child ih fields
    exact .opening (ih fields)
  · intro st result scanned closing fields
    exact .nil scanned closing
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost
      scanned notClosing headSource tailSource ihHead ihTail fields
    exact .cons (st:=reader fields st) (result:=result) scanned notClosing (ihHead fields) (ihTail fields)

/-- Finite recursive PRINT consults names and heap cells, not the atomic-field
    map. Replacing that map retains its original registers, requests and cost. -/
theorem print_object_cost {context : AssemblyPrinter.PrintContext} {st : AssemblyLisp.EvalState}
    {names : X86.SymbolNames} {pointer : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintObjectCost context st names pointer registers out requests cost) (fields : Nat → Option Cell) :
    PrintObjectCost context {st with atomicFields:=fields} names pointer registers out requests cost := by
  refine PrintObjectCost.rec
    (motive_1:=fun pointer registers out requests cost _=>PrintObjectCost context {st with atomicFields:=fields} names pointer registers out requests cost)
    (motive_2:=fun address marker registers out requests cost _=>PrintListCost context {st with atomicFields:=fields} names address marker registers out requests cost)
    ?_ ?_ ?_ ?_ ?_ source
  · intro offset name registers found nonzero;exact .atom found nonzero
  · intro address registers out requests cost child ih;exact .cons ih
  · intro address head marker registers middle requests cost found child ih;exact .proper found ih
  · intro address head tail marker registers middle out headRequests tailRequests headCost tailCost
      found headSource tailSource ihHead ihTail;exact .cons found ihHead ihTail
  · intro address head tail marker registers middle tailOut headRequests tailRequests headCost tailCost
      found nonzero headSource tailSource ihHead ihTail;exact .dotted found nonzero ihHead ihTail

theorem print_arguments_cost {context : AssemblyPrinter.PrintContext} {st : AssemblyLisp.EvalState}
    {names : X86.SymbolNames} {arguments first : Ptr} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List X86.TeletypeRequest} {cost : Nat}
    (source : PrintArgumentsCost context st names arguments first registers out requests cost) (fields : Nat → Option Cell) :
    PrintArgumentsCost context {st with atomicFields:=fields} names arguments first registers out requests cost := by
  cases source with
  | empty child => exact .empty (print_object_cost child fields)
  | nonempty nonzero child => exact .nonempty nonzero (print_object_cost child fields)

end SectorLisp.WasmBridge.FieldLift
#print axioms SectorLisp.WasmBridge.FieldLift.fetch
#print axioms SectorLisp.WasmBridge.FieldLift.read_cost
#print axioms SectorLisp.WasmBridge.FieldLift.print_object_cost
#print axioms SectorLisp.WasmBridge.FieldLift.print_arguments_cost
