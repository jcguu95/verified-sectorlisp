import SlispCompiler.Correctness.FullCompileInitialPointerBounds
import SlispCompiler.Correctness.FullImageNativeSourceLiveHeaderBiosEvents

/- Matching machine comparisons imply typed current field identity.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

theorem fullCompile_native_source_matching_fields
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : State} {node limit reserve : Nat} {localEnvironment head tail currentHead currentTail : Ptr}
    (compiled : Full.compile text=.ok image)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (cell : AssemblyLisp.fetch semantic.eval (.cell node)=some (currentHead,currentTail))
    (matched : (((encodePtr currentHead-BitVec.ofNat 16 (pointerWord head))==0) &&
      ((encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail))==0))=true) :
    currentHead=head ∧ currentTail=tail ∧
      AssemblyLisp.fetch semantic.eval (.cell node)=some (head,tail) := by
  have fields := assembly_fetch_words pre.representation.runtime.evaluation cell
  have originalBounds := (fullCompile_initialPointers_bounded compiled).2.2 head tail (List.mem_of_getElem? original)
  have guards := Bool.and_eq_true_iff.mp matched
  have headWord : encodePtr currentHead=encodePtr head := by
    have zero : encodePtr currentHead-BitVec.ofNat 16 (pointerWord head)=0 := by simpa using guards.1
    rw [pointerWord_encoded head] at zero
    have sum := congrArg (fun x : Word => x+encodePtr head) zero
    rw [BitVec.sub_add_cancel] at sum
    exact sum.trans (BitVec.zero_add _)
  have tailWord : encodePtr currentTail=encodePtr tail := by
    have zero : encodePtr currentTail-BitVec.ofNat 16 (pointerWord tail)=0 := by simpa using guards.2
    rw [pointerWord_encoded tail] at zero
    have sum := congrArg (fun x : Word => x+encodePtr tail) zero
    rw [BitVec.sub_add_cancel] at sum
    exact sum.trans (BitVec.zero_add _)
  have heads := encodePtr_injective pre.representation.runtime.evaluation.heap.capacity fields.1.1
    (ptrInHeap_mono staticBound originalBounds.1) headWord
  have tails := encodePtr_injective pre.representation.runtime.evaluation.heap.capacity fields.1.2
    (ptrInHeap_mono staticBound originalBounds.2) tailWord
  exact ⟨heads,tails,by simpa only [heads,tails] using cell⟩

end SlispCompiler.Correctness
