import SectorLisp.AssemblyReadWorld
import SectorLisp.LispBasic
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.AssemblyReader SectorLisp.X86
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
/- Recover the abstract proper-list object and its exact allocation from all
   actual finite READ rules, not from a desired final value.
   Aided by Muse Spark and Codex. -/
theorem readable_list_is_value {value : Value} (readable : Lisp.ReadableList value) :
    Lisp.ReadableValue value := by
  cases readable with
  | nil => exact Lisp.ReadableValue.atom 0
  | cons head tail => exact Lisp.ReadableValue.cons head tail

macro "full_image_read_language_branches" : tactic => `(tactic| (
  next =>
    intro st result out value events observed objectRun objectIH
    obtain ⟨tree,readable,built⟩ := objectIH
    exact ⟨tree,readable,built⟩
  next =>
    intro st token different nonempty
    exact ⟨.atom (internName token st.records st.finish).symbol,Lisp.ReadableValue.atom _,
      Lisp.BuildTree.atom st.eval.data _⟩
  next =>
    intro st out value events listRun listIH
    obtain ⟨tree,readable,built⟩ := listIH
    exact ⟨tree,readable_list_is_value readable,built⟩
  next =>
    intro st result observed closing
    exact ⟨.atom 0,Lisp.ReadableList.nil,Lisp.BuildTree.atom st.eval.data 0⟩
  next =>
    intro st result headState tailState head tail headEvents tailEvents observed nonclosing headRun tailRun headIH tailIH
    obtain ⟨headTree,headReadable,headBuilt⟩ := headIH
    obtain ⟨tailTree,tailReadable,tailBuilt⟩ := tailIH
    exact ⟨.cons headTree tailTree,Lisp.ReadableList.cons headReadable tailReadable,
      Lisp.BuildTree.cons headBuilt tailBuilt⟩
))

theorem fullImage_read_language_value {context : ReaderContext} {st out : ReaderState}
    {result : Ptr} {events : List BiosEvent} (run : Read context st out result events) :
    ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result := by
  refine Read.rec
    (motive_1:=fun st out result events _ => ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    (motive_2:=fun token st out result events _ => ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    (motive_3:=fun st out result events _ => ∃ tree,Lisp.ReadableList tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    ?_ ?_ ?_ ?_ ?_ run
  full_image_read_language_branches

theorem fullImage_read_object_language_value {context : ReaderContext} {token : List Byte} {st out : ReaderState}
    {result : Ptr} {events : List BiosEvent} (run : ReadObject context token st out result events) :
    ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result := by
  refine ReadObject.rec
    (motive_1:=fun st out result events _ => ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    (motive_2:=fun token st out result events _ => ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    (motive_3:=fun st out result events _ => ∃ tree,Lisp.ReadableList tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    ?_ ?_ ?_ ?_ ?_ run
  full_image_read_language_branches

theorem fullImage_read_list_language_value {context : ReaderContext} {st out : ReaderState}
    {result : Ptr} {events : List BiosEvent} (run : ReadList context st out result events) :
    ∃ tree,Lisp.ReadableList tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result := by
  refine ReadList.rec
    (motive_1:=fun st out result events _ => ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    (motive_2:=fun token st out result events _ => ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    (motive_3:=fun st out result events _ => ∃ tree,Lisp.ReadableList tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result)
    ?_ ?_ ?_ ?_ ?_ run
  full_image_read_language_branches

theorem fullImage_read_language_observation {context : ReaderContext} {st out : ReaderState}
    {result : Ptr} {events : List BiosEvent} (run : Read context st out result events)
    (valid : Lisp.Valid st.eval.data) :
    ∃ tree,Lisp.ReadableValue tree ∧ Lisp.BuildTree st.eval.data tree out.eval.data result ∧
      Represents out.eval.data.heap result tree ∧
      observeBiosEvents st.eval.world events=some out.eval.world := by
  obtain ⟨tree,readable,built⟩ := fullImage_read_language_value run
  exact ⟨tree,readable,built,(Lisp.buildTree_valid built valid).2.2.2,read_world_observed run⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.readable_list_is_value
#print axioms SlispCompiler.Correctness.fullImage_read_language_value
#print axioms SlispCompiler.Correctness.fullImage_read_object_language_value
#print axioms SlispCompiler.Correctness.fullImage_read_list_language_value
#print axioms SlispCompiler.Correctness.fullImage_read_language_observation
