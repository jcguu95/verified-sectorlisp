import SlispCompiler.Correctness.FullImageObjectAtomOrdinaryContract
import SlispCompiler.Correctness.FullImageListOrdinaryConsSourceReturn
import SlispCompiler.Correctness.FullImageObjectListOrdinaryReturnContract
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
/- All source ObjectStack/ListStack constructors discharge the actual native
   ordinary RunControl/Core/BIOS return duties. Original allowance16 and budgets are unchanged. READ's outer
   token-to-object path and full end-to-end Goal remain separate duties; no machine-success child premise remains.
   Aided by Muse Spark and Codex. -/
macro "reader_object_list_ordinary_return_branches" compiled:ident : tactic => `(tactic| (
  next =>
    intro st result out value events budget observed objectRun objectIH
    trivial
  next =>
    intro st token different nonempty
    exact fullCompile_object_atom_ordinary_contract $compiled different nonempty (by change 4≤16;decide)
  next =>
    intro st out value events budget listRun listIH
    exact fullImage_object_list_ordinary_return_contract listIH
  next =>
    intro st result observed closing
    exact fullCompile_list_nil_ordinary_return_contract $compiled observed closing
  next =>
    intro st result headState tailState head tail headEvents tailEvents headBudget tailBudget
      observed nonclosing headRun tailRun headIH tailIH
    exact fullCompile_list_ordinary_cons_return_contract $compiled observed nonclosing headRun tailRun headIH tailIH
))

/-- The complete object derivation, including arbitrarily nested lists,
yields real native8/12 return for every represented entry satisfying the
explicit original resource/environment assumptions in the contract. -/
theorem fullCompile_object_stack_ordinary_return_contract {text : String} {image : Image}
    {source finalState : AssemblyReader.ReaderState} {token : List Byte} {value : Ptr}
    {events : List BiosEvent} {budget : Nat}
    (compiled : Full.compile text=.ok image)
    (certificate : AssemblyReader.ObjectStack fullImageReaderContext token source finalState value events budget) :
    FullImageObjectOrdinaryReturnContract image token source finalState value events budget := by
  refine AssemblyReader.ObjectStack.rec
    (motive_1 := fun st out value events budget _ => True)
    (motive_2 := fun token st out value events budget _ => FullImageObjectOrdinaryReturnContract image token st out value events budget)
    (motive_3 := fun st out value events budget _ => FullImageListOrdinaryReturnContract image st out value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_object_list_ordinary_return_branches compiled

/-- Every list constructor uses its actual source head and tail, original
ListStack budget, genuine CALL295/CALL299 and normal native Cons return.
No successful machine child remains a premise of this uniform theorem. -/
theorem fullCompile_list_stack_ordinary_return_contract {text : String} {image : Image}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr}
    {events : List BiosEvent} {budget : Nat}
    (compiled : Full.compile text=.ok image)
    (certificate : AssemblyReader.ListStack fullImageReaderContext source finalState value events budget) :
    FullImageListOrdinaryReturnContract image source finalState value events budget := by
  refine AssemblyReader.ListStack.rec
    (motive_1 := fun st out value events budget _ => True)
    (motive_2 := fun token st out value events budget _ => FullImageObjectOrdinaryReturnContract image token st out value events budget)
    (motive_3 := fun st out value events budget _ => FullImageListOrdinaryReturnContract image st out value events budget)
    ?_ ?_ ?_ ?_ ?_ certificate
  reader_object_list_ordinary_return_branches compiled

/-- Source semantics alone supplies the finite original stack certificate.
The resulting contract quantifies over real entry states and yields BIOS
execution once its explicit whole-read resources/environment are supplied. -/
theorem fullCompile_read_object_ordinary_return_contract {text : String} {image : Image}
    {source finalState : AssemblyReader.ReaderState} {token : List Byte} {value : Ptr}
    {events : List BiosEvent} (compiled : Full.compile text=.ok image)
    (sourceRun : AssemblyReader.ReadObject fullImageReaderContext token source finalState value events) :
    ∃ budget,AssemblyReader.ObjectStack fullImageReaderContext token source finalState value events budget ∧
      FullImageObjectOrdinaryReturnContract image token source finalState value events budget := by
  obtain ⟨budget,certificate⟩ := AssemblyReader.object_stack_exists sourceRun
  exact ⟨budget,certificate,fullCompile_object_stack_ordinary_return_contract compiled certificate⟩

theorem fullCompile_read_list_ordinary_return_contract {text : String} {image : Image}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent}
    (compiled : Full.compile text=.ok image)
    (sourceRun : AssemblyReader.ReadList fullImageReaderContext source finalState value events) :
    ∃ budget,AssemblyReader.ListStack fullImageReaderContext source finalState value events budget ∧
      FullImageListOrdinaryReturnContract image source finalState value events budget := by
  obtain ⟨budget,certificate⟩ := AssemblyReader.list_stack_exists sourceRun
  exact ⟨budget,certificate,fullCompile_list_stack_ordinary_return_contract compiled certificate⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_object_stack_ordinary_return_contract
#print axioms SlispCompiler.Correctness.fullCompile_list_stack_ordinary_return_contract
#print axioms SlispCompiler.Correctness.fullCompile_read_object_ordinary_return_contract
#print axioms SlispCompiler.Correctness.fullCompile_read_list_ordinary_return_contract
