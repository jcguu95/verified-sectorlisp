import SlispCompiler.Correctness.FullImageReaderConsByteFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Current full compiler supplies the whole relocated allocation window.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_reader_cons_allocation_loaded {text : String} {image : Image}
    {before : State} {target : Nat} (compiled : Full.compile text=.ok image)
    (code : CodeBytesLoaded image before) (found : lookupLabel image.labels 6=.ok target) :
    NativeConsAllocationLoaded image before target ∧ target+33≤65536 := by
  obtain ⟨actual,tail,actualFound,tailFound,base,whole⟩ := fullCompile_nativeConsAllocationCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have sameTail : tail=246 := by
    rw [fullCompile_rawLabel246 compiled] at tailFound
    exact (Except.ok.inj tailFound).symm
  subst tail
  have loaded := nativeConsAllocationLoaded_of_code base whole code
  have size := congrArg List.length whole
  have guardSize : (Full.stackGuard.map Asm.size).sum=12 := by decide
  simp only [List.length_take,List.length_drop,List.length_map] at size
  have allocationSize : (nativeConsAllocationBytes target 246).length=9 := by
    simp [nativeConsAllocationBytes,relativeBytes,wordBytes]
  rw [allocationSize,guardSize] at size
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  exact ⟨loaded,by omega⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_allocation_loaded
