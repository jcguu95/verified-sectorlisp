import SectorLispWasm.RepairedPrintAliasContext
import SectorLispWasm.RepairedRecordConcreteAnnotation
import SectorLispWasm.RepairedRawFieldView

namespace SectorLisp.WasmBridge.PrintAliasContext
open RepairedReader

/-- Native READ's nine observed shell cells, retaining every other prefix cell
    as an arbitrary background. This adapter does not fabricate a source READ.
    The concrete runtime receipt separately checks all these nine fields. -/
def observedHeap (background : Heap) : Heap := fun address =>
  if address<10007 then
    if address=0 then some (.atom 47,.atom 0) else
    if address=1 then some (.atom 12,.cell 0) else
    if address=2 then some (.cell 1,.atom 0) else
    if address=3 then some (.atom 28,.cell 2) else
    if address=10002 then some (.cell 10001,.atom 0) else
    if address=10003 then some (.atom 12,.cell 10002) else
    if address=10004 then some (.cell 10003,.atom 0) else
    if address=10005 then some (.cell 3,.cell 10004) else
    if address=10006 then some (.atom 50,.cell 10005) else background address
  else none

def observedNames : SourceNames := ⟨InitialBuiltins.originalRecords++[(478,[65])],480⟩

/-- The actual parse wrapper clears cache and the input/echo stream before
    evaluation. Raw atom fields are those of the carried physical records. -/
def observedState (background : Heap) : AssemblyLisp.EvalState :=
  ⟨⟨observedHeap background,10007⟩,rawFields (recordByte observedNames.records),0,⟨[],[]⟩⟩

theorem observed_shell (background : Heap) : Shell (observedState background) (.cell 10001) := by
  constructor
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · simp [observedState,observedHeap]
  · intro address outside
    change 10007≤address at outside
    simp [observedState,observedHeap,show ¬address<10007 by omega]
  · change 9088<10007
    decide

/-- The initialized original name records and actual newly interned A record
    give the actual EQ spelling at symbol47, independent of the heap payload. -/
theorem observed_eq_spelling : observedNames.spelling 47=some [69,81] := by
  decide

/-- Every heap background with the actual nine READ shell cells has an ORIGINAL
    Eval execution returning NIL through the noncanonical PRINT branch, with
    exact cost20 and two ordered teletype events. This is a source witness for
    the observed evaluator start; source READ of the 20032-byte concrete input
    and a kernel-checked actual whole-program machine run remain separate. -/
theorem observed_original_nil (background : Heap) :
    ∃ out events, AssemblyLisp.Eval (originalPrimitiveEffects RecordConcrete.carriedMetadata)
      (observedState background) (.cell 10006) (.atom 0) out (.atom 0) events ∧
      NamedEvalCost RecordConcrete.carriedMetadata (observedState background) (.cell 10006) (.atom 0)
        out (.atom 0) events 20 observedNames observedNames ∧ events.length=2 := by
  exact original_atom_print_alias_erases (observedState background) observedNames (.cell 10001)
    (observed_shell background) observed_eq_spelling (by trivial)

end SectorLisp.WasmBridge.PrintAliasContext
#print axioms SectorLisp.WasmBridge.PrintAliasContext.observed_shell
#print axioms SectorLisp.WasmBridge.PrintAliasContext.observed_eq_spelling
#print axioms SectorLisp.WasmBridge.PrintAliasContext.observed_original_nil
