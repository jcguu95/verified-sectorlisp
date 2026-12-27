import SectorLispWasm.RepairedOriginalReadCompute
import SectorLispWasm.InitialSource
import SectorLispWasm.OriginalReadDeterminism

namespace SectorLisp.WasmBridge.FrozenInitialReadGap
open X86 AssemblyReader
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def inputBytes : List Byte := [40,67,65,82,32,40,81,85,79,84,69,32,65,41,41,32]
def inputKeys : List BiosKey := inputBytes.map (fun byte=>⟨0,byte⟩)
private def start : OriginalReadCompute.State := ⟨[],0,InitialBuiltins.originalRecords,478,0,0,inputKeys,[]⟩
private def computed : Option OriginalReadCompute.Output := OriginalReadCompute.read browserReaderContext 32 start

private theorem original_start : OriginalReadCompute.source InitialSource.atomicFields start=
    InitialSource.reader ⟨inputKeys,[]⟩ := rfl

private theorem computed_snapshot : computed.map (fun out=>
    (decide (out.pointer=.cell 3),out.state.next,out.state.finish,out.cost,out.state.keys.length))=
      some (true,4,480,31,0) := by decide +kernel

private theorem original_new_atom_field_missing (state : OriginalReadCompute.State) :
    AssemblyLisp.fetch (OriginalReadCompute.source InitialSource.atomicFields state).eval (.atom 478)=none := by
  change InitialSource.atomicFields 478=none
  cases found : InitialSource.atomicFields 478 with
  | none => rfl
  | some pair =>
    rcases pair with ⟨p,q⟩
    have bound:=((InitialSource.atomic_fields_iff 478 p q).mp found).1
    omega

/-- A genuine small ORIGINAL initialized READ witness. The exact root, heap
frontier/name frontier/cost/consumed input are computed above; its frozen new-atom
field is absent. This is a source result, not a whole-program nonexistence claim. -/
private theorem original_read_missing_new_field : ∃ out events cost,
    ReadCost browserReaderContext (InitialSource.reader ⟨inputKeys,[]⟩) out (.cell 3) events cost ∧
    out.eval.data.next=4 ∧ out.finish=480 ∧ cost=31 ∧
    AssemblyLisp.fetch out.eval (.atom 478)=none := by
  cases found : computed with
  | none =>
    have snapshot:=computed_snapshot
    simp only [found,Option.map_none] at snapshot
    cases snapshot
  | some result =>
    have snapshot:=computed_snapshot
    simp only [found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at snapshot
    have pointer : result.pointer=.cell 3 := of_decide_eq_true snapshot.1
    obtain ⟨events,read⟩:=(OriginalReadCompute.sound browserReaderContext InitialSource.atomicFields 32).1 start result found
    refine ⟨OriginalReadCompute.source InitialSource.atomicFields result.state,events,result.cost,?_,snapshot.2.1,snapshot.2.2.1,snapshot.2.2.2.1,original_new_atom_field_missing result.state⟩
    simpa only [original_start,pointer] using read

/-- A selected original CAR call cannot succeed when its new-atom field is
absent. The initialized WASM probe independently succeeds with raw word65.
Enclosing original Eval nonexistence and all metadata choices remain separate. -/
private theorem original_car_missing_field {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {arguments environment result tail : Ptr} {events : List BiosEvent}
    (argumentsFound : AssemblyLisp.fetch st arguments=some (.atom 478,tail))
    (missing : AssemblyLisp.fetch st (.atom 478)=none) :
    ¬AssemblyLisp.Apply effects st (.atom 34) arguments environment out result events := by
  intro run
  cases run <;> simp_all [AssemblyLisp.builtinKind]

private theorem quoted_eval_unique {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {index : Nat} {arguments environment value rest result : Ptr}
    {events : List BiosEvent}
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 12,arguments))
    (selected : AssemblyLisp.fetch st arguments=some (value,rest))
    (run : AssemblyLisp.Eval effects st (.cell index) environment out result events) :
    out=st ∧ result=value ∧ events=[] := by
  cases run <;> simp_all

private theorem nil_evlis_unique {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {environment result : Ptr} {events : List BiosEvent}
    (run : AssemblyLisp.Evlis effects st (.atom 0) environment out result events) :
    out=st ∧ result=.atom 0 ∧ events=[] := by
  cases run <;> simp_all

private theorem single_quote_evlis_unique {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {environment result : Ptr} {events : List BiosEvent}
    (listNode : AssemblyLisp.fetch st (.cell 2)=some (.cell 1,.atom 0))
    (quoteNode : AssemblyLisp.fetch st (.cell 1)=some (.atom 12,.cell 0))
    (valueNode : AssemblyLisp.fetch st (.cell 0)=some (.atom 478,.atom 0))
    (run : AssemblyLisp.Evlis effects st (.cell 2) environment out result events) :
    out=AssemblyLisp.alloc st (.atom 478) (.atom 0) ∧ result=.cell st.data.next ∧ events=[] := by
  cases run with
  | @cons _ st1 st2 _ expression savedTail _ value values ev1 ev2 different found headSource tailSource =>
    have pair:=Prod.mk.inj (Option.some.inj (found.symm.trans listNode))
    rcases pair with ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩:=quoted_eval_unique quoteNode valueNode headSource
    obtain ⟨rfl,rfl,rfl⟩:=nil_evlis_unique tailSource
    exact ⟨rfl,rfl,rfl⟩

/-- Every original Eval derivation from this exact read graph fails before
CAR can succeed, for ANY primitive effects and either original mixed GC order.
The field and graph are original source facts, not a future machine premise. -/
private theorem original_eval_missing_field {effects : AssemblyLisp.PrimitiveEffects}
    {st out : AssemblyLisp.EvalState} {environment result : Ptr} {events : List BiosEvent}
    (rootNode : AssemblyLisp.fetch st (.cell 3)=some (.atom 34,.cell 2))
    (listNode : AssemblyLisp.fetch st (.cell 2)=some (.cell 1,.atom 0))
    (quoteNode : AssemblyLisp.fetch st (.cell 1)=some (.atom 12,.cell 0))
    (valueNode : AssemblyLisp.fetch st (.cell 0)=some (.atom 478,.atom 0))
    (missing : AssemblyLisp.fetch st (.atom 478)=none) :
    ¬AssemblyLisp.Eval effects st (.cell 3) environment out result events := by
  intro run
  cases run with
  | quoted node selected => simp_all
  | conditional node child => simp_all
  | application node notQuote notCond first second collection =>
    have pair:=Prod.mk.inj (Option.some.inj (node.symm.trans rootNode))
    rcases pair with ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩:=single_quote_evlis_unique listNode quoteNode valueNode first
    have found : AssemblyLisp.fetch (AssemblyLisp.alloc st (.atom 478) (.atom 0)) (.cell st.data.next)=
        some (.atom 478,.atom 0) := by
      simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
    exact original_car_missing_field found missing second

/-- The tiny computed ORIGINAL READ returns the same four-cell graph as the
initialized shipped WASM probe. This is a kernel computation, not native_decide. -/
private theorem computed_layout : computed.map (fun out=>out.state.cells)=
    some [(3,(.atom 34,.cell 2)),(2,(.cell 1,.atom 0)),(1,(.atom 12,.cell 0)),(0,(.atom 478,.atom 0))] := by
  decide +kernel

/-- A full genuine ORIGINAL initialized READ witness whose original Eval
cannot succeed for ANY effects/environment/outcome. This quantifies over every
Eval derivation from this endpoint; it does not assert all READ witnesses or
all refinement directions have been settled. -/
private theorem original_read_then_no_eval : ∃ out events,
    ReadCost browserReaderContext (InitialSource.reader ⟨inputKeys,[]⟩) out (.cell 3) events 31 ∧
    out.eval.data.next=4 ∧ out.finish=480 ∧
    ∀ (effects : AssemblyLisp.PrimitiveEffects) (environment : Ptr) (final : AssemblyLisp.EvalState)
      (result : Ptr) (trace : List BiosEvent), ¬AssemblyLisp.Eval effects out.eval (.cell 3) environment final result trace := by
  cases found : computed with
  | none =>
    have snapshot:=computed_snapshot
    simp only [found,Option.map_none] at snapshot
    cases snapshot
  | some result =>
    have snapshot:=computed_snapshot
    simp only [found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at snapshot
    have pointer : result.pointer=.cell 3 := of_decide_eq_true snapshot.1
    have cells:=computed_layout
    simp only [found,Option.map_some,Option.some.injEq] at cells
    obtain ⟨events,read⟩:=(OriginalReadCompute.sound browserReaderContext InitialSource.atomicFields 32).1 start result found
    refine ⟨OriginalReadCompute.source InitialSource.atomicFields result.state,events,?_,snapshot.2.1,snapshot.2.2.1,?_⟩
    · simpa only [original_start,pointer,snapshot.2.2.2.1] using read
    · intro effects environment final value trace
      apply original_eval_missing_field
      · change OriginalReadCompute.heap result.state.cells 3=some (.atom 34,.cell 2)
        rw [cells];decide +kernel
      · change OriginalReadCompute.heap result.state.cells 2=some (.cell 1,.atom 0)
        rw [cells];decide +kernel
      · change OriginalReadCompute.heap result.state.cells 1=some (.atom 12,.cell 0)
        rw [cells];decide +kernel
      · change OriginalReadCompute.heap result.state.cells 0=some (.atom 478,.atom 0)
        rw [cells];decide +kernel
      · exact original_new_atom_field_missing result.state

/-- Every ORIGINAL Read from the fixed physical InitialSource for this input
has the same returned state/result/events/cost. Consequently none admits a
successful original Eval, for any effects, environment or mixed GC choice.
This fixes the original InitialSource; other metadata/initial states and the
intended refinement direction must be assessed separately. -/
theorem all_original_read_then_no_eval {parsed : ReaderState} {root : Ptr} {events : List BiosEvent}
    (read : AssemblyReader.Read browserReaderContext (InitialSource.reader ⟨inputKeys,[]⟩) parsed root events) :
    ∀ (effects : AssemblyLisp.PrimitiveEffects) (environment : Ptr) (out : AssemblyLisp.EvalState)
      (result : Ptr) (trace : List BiosEvent), ¬AssemblyLisp.Eval effects parsed.eval root environment out result trace := by
  obtain ⟨witness,readEvents,source,frontier,finish,noEval⟩:=original_read_then_no_eval
  obtain ⟨cost,costed⟩:=read_cost_exists browserReaderContext read
  obtain ⟨rfl,rfl,rfl,rfl⟩:=original_read_cost_deterministic browserReaderContext source parsed root events cost costed
  exact noEval

end SectorLisp.WasmBridge.FrozenInitialReadGap
#print axioms SectorLisp.WasmBridge.FrozenInitialReadGap.all_original_read_then_no_eval
