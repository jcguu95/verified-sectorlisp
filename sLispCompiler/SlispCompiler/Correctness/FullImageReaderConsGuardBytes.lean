import SlispCompiler.Correctness.FullImageReaderGuardLive
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual same compiler native6 stack and heap normal guard windows.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_reader_cons_stack_guard_bytes {text : String} {image : Image} {target : Nat}
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 6=.ok target) :
    image.layout.codeStart≤target ∧ (image.code.drop (target-image.layout.codeStart)).take 9=
      [0x3b,0x26,0xfc,0xff,0x72,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8) := by
  obtain ⟨actual,actualFound,base,first⟩ := fullCompile_nativeConsGuardBranchCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨other,otherFound,_,last⟩ := fullCompile_nativeConsGuardSkipCode compiled
  have same : other=target := by rw [found] at otherFound;exact (Except.ok.inj otherFound).symm
  subst other
  refine ⟨base,?_⟩
  rw [show (9 : Nat)=6+3 by decide,List.take_add,first]
  simp only [List.drop_drop]
  rw [last]
  rfl

theorem fullCompile_reader_cons_heap_guard_bytes {text : String} {image : Image} {target : Nat}
    (compiled : Full.compile text=.ok image) (found : lookupLabel image.labels 6=.ok target) :
    image.layout.codeStart≤target+12 ∧ (image.code.drop (target+12-image.layout.codeStart)).take 9=
      [0x3b,0x0e,0xfe,0xff,0x77,0x03,0xe9,0x03,0x00].map (BitVec.ofNat 8) := by
  obtain ⟨actual,overflow,actualFound,_,base,whole⟩ := fullCompile_nativeConsHeapBranchCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have guardSize : (Full.stackGuard.map Asm.size).sum=12 := by decide
  have offset : target-image.layout.codeStart+12=target+12-image.layout.codeStart := by omega
  have headBytes := congrArg (List.take 9) whole
  rw [guardSize,offset] at headBytes
  refine ⟨by omega,?_⟩
  simpa [List.take_take,nativeConsHeapBranchBytes,List.map_append,List.take_append] using headBytes
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_stack_guard_bytes
#print axioms SlispCompiler.Correctness.fullCompile_reader_cons_heap_guard_bytes
