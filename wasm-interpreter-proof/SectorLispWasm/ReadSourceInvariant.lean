import SectorLispWasm.ReadSimulation
import SectorLispWasm.EvalMemory

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Pure source facts needed by evaluator fetch after READ; no machine state,
execution or proposed successor representation is part of this invariant. -/
structure ReaderSourceInvariant (st : AssemblyReader.ReaderState) : Prop where
  domain : ∀ index p q, st.eval.data.heap index=some (p,q) → index<st.eval.data.next
  children : ∀ index p q, st.eval.data.heap index=some (p,q) → Encodable p ∧ Encodable q
  names : ∀ symbol name, (symbol,name)∈st.records → symbol<32768

/-- Ordered lookup cannot return an offset outside the represented source names. -/
theorem reader_name_encoded (token : List X86.Byte) (records : List (Nat × List X86.Byte))
    (names : ∀ symbol name, (symbol,name)∈records → symbol<32768)
    {symbol : Nat} (found : X86.firstInitialName token records=some symbol) : symbol<32768 := by
  induction records with
  | nil => simp [X86.firstInitialName] at found
  | cons record records ih =>
    rcases record with ⟨offset,name⟩
    by_cases same : name=token
    · simp only [X86.firstInitialName,same,ite_true,Option.some.injEq] at found
      subst symbol; exact names offset name (by simp)
    · have later : X86.firstInitialName token records=some symbol := by
        simpa only [X86.firstInitialName,ite_eq_right same] using found
      exact ih (fun symbol name member=>names symbol name (List.mem_cons_of_mem _ member)) later

theorem ReaderSourceInvariant.afterScan {st : AssemblyReader.ReaderState}
    (invariant : ReaderSourceInvariant st) (context : AssemblyReader.ReaderContext) (result : X86.TokenScanResult) :
    ReaderSourceInvariant (AssemblyReader.scanState context st result) :=
  ⟨invariant.domain,invariant.children,invariant.names⟩

/-- Both existing-name and new-name cases preserve the source invariant and
return an encodable atom; the source frontier resource bounds the new offset. -/
theorem ReaderSourceInvariant.afterIntern {st : AssemblyReader.ReaderState}
    (invariant : ReaderSourceInvariant st) (token : List X86.Byte)
    (bound : (AssemblyReader.internState st token).finish≤32768) :
    ReaderSourceInvariant (AssemblyReader.internState st token) ∧
      Encodable (.atom (X86.internName token st.records st.finish).symbol) := by
  cases lookup : X86.firstInitialName token st.records with
  | some symbol =>
    have encoded:=reader_name_encoded token st.records invariant.names lookup
    refine ⟨⟨invariant.domain,invariant.children,?_⟩,?_⟩
    · simpa only [AssemblyReader.internState,X86.internName,lookup] using invariant.names
    · simpa only [X86.internName,lookup,Encodable] using encoded
  | none =>
    have finish : st.finish+token.length+1≤32768 := by
      simpa only [AssemblyReader.internState,X86.internName,lookup] using bound
    refine ⟨⟨invariant.domain,invariant.children,?_⟩,?_⟩
    · intro symbol name member
      simp only [AssemblyReader.internState,X86.internName,lookup,List.mem_append,List.mem_singleton] at member
      rcases member with old | new
      · exact invariant.names symbol name old
      · cases new; omega
    · change (X86.internName token st.records st.finish).symbol<32768
      simp only [X86.internName,lookup]; omega

/-- The source cons update adds exactly one allocated cell with encodable children. -/
theorem ReaderSourceInvariant.afterAlloc {st : AssemblyReader.ReaderState}
    (invariant : ReaderSourceInvariant st) (p q : Ptr) (hp : Encodable p) (hq : Encodable q) :
    ReaderSourceInvariant (AssemblyReader.allocState st p q) := by
  refine ⟨?_,?_,invariant.names⟩
  · intro index a c found
    change (if index=st.eval.data.next then some (p,q) else st.eval.data.heap index)=some (a,c) at found
    change index<st.eval.data.next+1
    by_cases equal : index=st.eval.data.next
    · omega
    · simp only [equal,ite_false] at found
      have before:=invariant.domain index a c found; omega
  · intro index a c found
    change (if index=st.eval.data.next then some (p,q) else st.eval.data.heap index)=some (a,c) at found
    by_cases equal : index=st.eval.data.next
    · simp only [equal,ite_true,Option.some.injEq,Prod.mk.injEq] at found
      rcases found with ⟨rfl,rfl⟩; exact ⟨hp,hq⟩
    · simp only [equal,ite_false] at found; exact invariant.children index a c found

/-- This is a SOURCE postcondition. In particular, atomic fields remain the old partial
map, as required by the original reader semantics; no physical memory fact is inferred. -/
def ReaderSourceResult (st out : AssemblyReader.ReaderState) (value : Ptr) : Prop :=
  ReaderSourceInvariant out ∧ Encodable value ∧ out.eval.atomicFields=st.eval.atomicFields

def ReaderSourceDuty (st out : AssemblyReader.ReaderState) (value : Ptr) : Prop :=
  ReaderSourceInvariant st → out.finish≤32768 →
    (∀ index, index<out.eval.data.next → Encodable (.cell index)) → ReaderSourceResult st out value

private theorem reader_source_token (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult) (out : AssemblyReader.ReaderState)
    (value : Ptr) (child : ReaderSourceDuty (AssemblyReader.scanState context st result) out value) :
    ReaderSourceDuty st out value := by
  intro invariant bound widths
  exact child (invariant.afterScan context result) bound widths

private theorem reader_source_atom (st : AssemblyReader.ReaderState) (token : List X86.Byte) :
    ReaderSourceDuty st (AssemblyReader.internState st token)
      (.atom (X86.internName token st.records st.finish).symbol) := by
  intro invariant bound _
  obtain ⟨next,encoded⟩:=invariant.afterIntern token bound
  exact ⟨next,encoded,rfl⟩

private theorem reader_source_nil (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult) :
    ReaderSourceDuty st (AssemblyReader.scanState context st result) (.atom 0) := by
  intro invariant _ _
  exact ⟨invariant.afterScan context result,by change 0<32768; decide,rfl⟩

private theorem reader_source_cons (context : AssemblyReader.ReaderContext)
    (st : AssemblyReader.ReaderState) (result : X86.TokenScanResult)
    (headState tailState : AssemblyReader.ReaderState) (head tail : Ptr)
    (headEvents tailEvents : List X86.BiosEvent) (headCost tailCost : Nat)
    (headBudget : ReadObjectCost context result.token (AssemblyReader.scanState context st result)
      headState head headEvents headCost)
    (tailBudget : ReadListCost context headState tailState tail tailEvents tailCost)
    (headDuty : ReaderSourceDuty (AssemblyReader.scanState context st result) headState head)
    (tailDuty : ReaderSourceDuty headState tailState tail) :
    ReaderSourceDuty st (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next) := by
  intro invariant bound widths
  obtain ⟨_,headEffects,_,_⟩:=read_object_cost_observations context headBudget
  obtain ⟨_,tailEffects,_,_⟩:=read_list_cost_observations context tailBudget
  have headBound : headState.finish≤32768 := by
    have later:=tailEffects.frontier
    change tailState.finish≤32768 at bound; omega
  have tailBound : tailState.finish≤32768 := bound
  have headWidths : ∀ index, index<headState.eval.data.next → Encodable (.cell index) := by
    intro index before; apply widths
    change index<tailState.eval.data.next+1
    have later:=tailEffects.heap; omega
  have tailWidths : ∀ index, index<tailState.eval.data.next → Encodable (.cell index) := by
    intro index before; apply widths
    change index<tailState.eval.data.next+1; omega
  obtain ⟨headInvariant,hHead,headAtomic⟩:=headDuty (invariant.afterScan context result) headBound headWidths
  obtain ⟨tailInvariant,hTail,tailAtomic⟩:=tailDuty headInvariant tailBound tailWidths
  refine ⟨tailInvariant.afterAlloc head tail hHead hTail,?_,?_⟩
  · apply widths; change tailState.eval.data.next<tailState.eval.data.next+1; omega
  · exact tailAtomic.trans headAtomic

/-- Mutual ORIGINAL source-cost induction preserves the allocated domain, every
stored child encoding, all name offsets and the unchanged partial atomic-field map.
Only initial source invariants and final SOURCE resource bounds are premises. -/
theorem read_cost_source_invariant (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadCost context st out value events cost) : ReaderSourceDuty st out value := by
  refine ReadCost.rec
    (motive_1:=fun st out value _ _ _=>ReaderSourceDuty st out value)
    (motive_2:=fun _ st out value _ _ _=>ReaderSourceDuty st out value)
    (motive_3:=fun st out value _ _ _=>ReaderSourceDuty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    exact reader_source_token context st result out value ih
  · intro st token opening nonempty; exact reader_source_atom st token
  · intro st out value events cost child ih; exact ih
  · intro st result parsed closing; exact reader_source_nil context st result
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact reader_source_cons context st result headState tailState head tail headEvents tailEvents
      headCost tailCost headSource tailSource ihHead ihTail

/-- Mutual ORIGINAL source-cost induction preserves the allocated domain, every
stored child encoding, all name offsets and the unchanged partial atomic-field map.
Only initial source invariants and final SOURCE resource bounds are premises. -/
theorem read_object_cost_source_invariant (context : AssemblyReader.ReaderContext)
    {token : List X86.Byte} {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadObjectCost context token st out value events cost) : ReaderSourceDuty st out value := by
  refine ReadObjectCost.rec
    (motive_1:=fun st out value _ _ _=>ReaderSourceDuty st out value)
    (motive_2:=fun _ st out value _ _ _=>ReaderSourceDuty st out value)
    (motive_3:=fun st out value _ _ _=>ReaderSourceDuty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    exact reader_source_token context st result out value ih
  · intro st token opening nonempty; exact reader_source_atom st token
  · intro st out value events cost child ih; exact ih
  · intro st result parsed closing; exact reader_source_nil context st result
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact reader_source_cons context st result headState tailState head tail headEvents tailEvents
      headCost tailCost headSource tailSource ihHead ihTail

/-- Mutual ORIGINAL source-cost induction preserves the allocated domain, every
stored child encoding, all name offsets and the unchanged partial atomic-field map.
Only initial source invariants and final SOURCE resource bounds are premises. -/
theorem read_list_cost_source_invariant (context : AssemblyReader.ReaderContext)
    {st out : AssemblyReader.ReaderState} {value : Ptr} {events : List X86.BiosEvent} {cost : Nat}
    (source : ReadListCost context st out value events cost) : ReaderSourceDuty st out value := by
  refine ReadListCost.rec
    (motive_1:=fun st out value _ _ _=>ReaderSourceDuty st out value)
    (motive_2:=fun _ st out value _ _ _=>ReaderSourceDuty st out value)
    (motive_3:=fun st out value _ _ _=>ReaderSourceDuty st out value)
    ?_ ?_ ?_ ?_ ?_ source
  · intro st result out value events cost parsed child ih
    exact reader_source_token context st result out value ih
  · intro st token opening nonempty; exact reader_source_atom st token
  · intro st out value events cost child ih; exact ih
  · intro st result parsed closing; exact reader_source_nil context st result
  · intro st result headState tailState head tail headEvents tailEvents headCost tailCost parsed closing headSource tailSource ihHead ihTail
    exact reader_source_cons context st result headState tailState head tail headEvents tailEvents
      headCost tailCost headSource tailSource ihHead ihTail

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.reader_name_encoded

#print axioms SectorLisp.WasmBridge.ReaderSourceInvariant.afterScan

#print axioms SectorLisp.WasmBridge.ReaderSourceInvariant.afterIntern

#print axioms SectorLisp.WasmBridge.ReaderSourceInvariant.afterAlloc

#print axioms SectorLisp.WasmBridge.read_cost_source_invariant

#print axioms SectorLisp.WasmBridge.read_object_cost_source_invariant

#print axioms SectorLisp.WasmBridge.read_list_cost_source_invariant
