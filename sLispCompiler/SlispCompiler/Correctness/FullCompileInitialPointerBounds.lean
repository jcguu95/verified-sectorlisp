import SlispCompiler.Correctness.FullCompileLoaderCertificate
import SlispCompiler.Correctness.FullImageNativeAtomDispatchMiss

/- Successful full compilation supplies original pointer bounds; no source
well-formedness premise is added to execution. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

def FullImageInitialPointersBounded (image : Image) : Prop :=
  PtrInHeap image.initialHeap.size image.sourceRoot ∧
  PtrInHeap image.initialHeap.size image.initialEnvironment ∧
  ∀ head tail, (head,tail)∈image.initialHeap.toList →
    PtrInHeap image.initialHeap.size head ∧ PtrInHeap image.initialHeap.size tail

theorem validateFullPointers_bounded {source : Image}
    (validated : Full.validateFullPointers source=.ok ()) : FullImageInitialPointersBounded source := by
  let valid : Ptr → Bool := fun p => match p with
    | .atom s => decide (s<32768) | .cell i => decide (i<source.initialHeap.size)
  have accepted : (!(valid source.sourceRoot) || !(valid source.initialEnvironment) ||
      source.initialHeap.any (fun (p,q) => !(valid p) || !(valid q)))=false := by
    cases h : (!(valid source.sourceRoot) || !(valid source.initialEnvironment) ||
      source.initialHeap.any (fun (p,q) => !(valid p) || !(valid q)))
    · rfl
    · change ((if (!(valid source.sourceRoot) || !(valid source.initialEnvironment) ||
        source.initialHeap.any (fun (p,q) => !(valid p) || !(valid q))) then
          .error (.invalid "source pointer is outside the initial represented heap") else .ok ()) : Result Unit)=.ok () at validated
      simp [h] at validated
  have parts := Bool.or_eq_false_iff.mp accepted
  have roots := Bool.or_eq_false_iff.mp parts.1
  have validRoot : valid source.sourceRoot=true := by cases h : valid source.sourceRoot <;> simp_all
  have validEnvironment : valid source.initialEnvironment=true := by cases h : valid source.initialEnvironment <;> simp_all
  refine ⟨?_,?_,?_⟩
  · cases h : source.sourceRoot <;> simpa [h,valid,PtrInHeap] using validRoot
  · cases h : source.initialEnvironment <;> simpa [h,valid,PtrInHeap] using validEnvironment
  · intro head tail member
    have fields := (Array.any_eq_false'.mp parts.2) (head,tail) (by simpa using member)
    cases head <;> cases tail <;> simpa [valid,PtrInHeap,Bool.or_eq_true] using fields

theorem compileImage_initialPointers_bounded {source image : Image}
    (compiled : Full.compileImage source=.ok image) : FullImageInitialPointersBounded image := by
  let layout := {source.layout with codeLimit:=65536}
  change (Full.validateFullLayout layout >>= fun _ => Full.validateFullPointers source >>= fun _ => _) = .ok image at compiled
  have validated : Full.validateFullPointers source=.ok () := by
    cases result : Full.validateFullLayout layout with
    | error failure => rw [result] at compiled;cases compiled
    | ok value =>
      cases value
      rw [result] at compiled
      exact resultUnitBind_eq_ok_left compiled
  have shape := compileImage_shape compiled
  rcases shape with ⟨_,_,_,_,heap,environment,root,_⟩
  simpa [FullImageInitialPointersBounded,heap,environment,root] using validateFullPointers_bounded validated

theorem fullCompile_initialPointers_bounded {text : String} {image : Image}
    (compiled : Full.compile text=.ok image) : FullImageInitialPointersBounded image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage)=.ok image at compiled
  cases result : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [result] at compiled;cases compiled
  | ok source => rw [result] at compiled;exact compileImage_initialPointers_bounded compiled

theorem fullCompile_original_head_word_equal_quote {text : String} {image : Image}
    {node : Nat} {head tail : Ptr}
    (compiled : Full.compile text=.ok image)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (equal : encodePtr (.atom 12)=BitVec.ofNat 16 (pointerWord head)) : head=.atom 12 := by
  have bounds := (fullCompile_initialPointers_bounded compiled).2.2 head tail (List.mem_of_getElem? original)
  apply encodePtr_injective (fullCompile_initial_heap_word_capacity compiled) bounds.1 (by change 12<32768;decide)
  rw [←pointerWord_encoded head]
  exact equal.symm

theorem fullCompile_original_head_word_equal_cond {text : String} {image : Image}
    {node : Nat} {head tail : Ptr}
    (compiled : Full.compile text=.ok image)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (equal : encodePtr (.atom 18)=BitVec.ofNat 16 (pointerWord head)) : head=.atom 18 := by
  have bounds := (fullCompile_initialPointers_bounded compiled).2.2 head tail (List.mem_of_getElem? original)
  apply encodePtr_injective (fullCompile_initial_heap_word_capacity compiled) bounds.1 (by change 18<32768;decide)
  rw [←pointerWord_encoded head]
  exact equal.symm

end SlispCompiler.Correctness
