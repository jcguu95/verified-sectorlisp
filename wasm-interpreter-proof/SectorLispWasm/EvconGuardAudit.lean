import SectorLispWasm.EvalCondControl

namespace SectorLisp.WasmBridge
open Wasm

/-- A concrete finite source heap used only to audit the missing Evcon guard implication. -/
def evconGuardHeap : Heap := fun index =>
  if index=0 then some (.atom 12,.cell 1)
  else if index=1 then some (.atom 4,.atom 0) else none

def evconGuardAtoms : Nat → Option Cell := fun symbol =>
  if symbol=0 then some (.atom 20,.atom 0)
  else if symbol=20 then some (.cell 0,.atom 10)
  else if symbol=10 then some (.atom 0,.atom 0) else none

/-- Finite original Evcon alone does NOT imply a non-NIL clause-list. No READ/PRINT
interface is used by this counterexample; the atomic map is explicit. This is not a
reachable initial browser-state example and does not establish a browser bug. -/
theorem evcon_nil_source_exists (effects : AssemblyLisp.PrimitiveEffects)
    (cache : X86.Word) (world : X86.BiosWorld) :
    let st : AssemblyLisp.EvalState:=⟨⟨evconGuardHeap,2⟩,evconGuardAtoms,cache,world⟩
    AssemblyLisp.Evcon effects st (.atom 0) (.atom 0) st (.atom 0) [] := by
  dsimp
  apply AssemblyLisp.Evcon.selected
    (clause:=.atom 20) (rest:=.atom 0) (test:=.cell 0) (payload:=.atom 10)
    (predicate:=.atom 4) (currentClause:=.atom 20) (currentRest:=.atom 0)
    (ignored:=.cell 0) (bodyTail:=.atom 10) (body:=.atom 0) (bodyRest:=.atom 0)
    (ev1:=[]) (ev2:=[])
  · rfl
  · rfl
  · exact AssemblyLisp.Eval.quoted (arguments:=.cell 1) (rest:=.atom 0) rfl rfl
  · decide
  · rfl
  · rfl
  · rfl
  · exact .nil _ _

/-- Actual Evcon's first post-tick guard receives exactly zero on this source input.
A final correctness theorem must derive a stronger reachable-state invariant or revise
this defensive guard; finite source evaluation alone cannot justify its success. -/
theorem evcon_nil_guard_input (s : StoreRecord) (f : Frame)
    (saved : f.locs[0]?=some (.int32 0)) :
    ReduceTrans (s,f,toEList (EvalCallBody.evcon.drop 1 |>.take 4))
      (s,f,[const32 0,const32 15,const32 0,.basic (.call 5)]) := by
  have step : ReduceTuple (s,f,toEList (EvalCallBody.evcon.drop 1 |>.take 4))
      (s,f,[const32 0,const32 15,const32 0,.basic (.call 5)]) :=
    reduce_append (Reduce.getLocal saved) [const32 15,const32 0,.basic (.call 5)]
  exact .tail .refl step

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.evcon_nil_source_exists
#print axioms SectorLisp.WasmBridge.evcon_nil_guard_input
