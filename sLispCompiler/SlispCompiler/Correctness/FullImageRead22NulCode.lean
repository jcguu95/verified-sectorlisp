import SlispCompiler.Correctness.FullImageRead22NulFrames
import SlispCompiler.Correctness.FullImageNativeSourceApplicationLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual compiled label22 tail bytes and their loaded RAM addresses.
aided by Muse Spark and Codex. -/
theorem fullCompile_read22_nul_code {text : String} {image : Image}
    {machine : Machine} {target : Nat}
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22=.ok target) :
    target+16≤65536 ∧ (∀ i byte, ([0x88,0x3d,0x96,0xc3].map (BitVec.ofNat 8))[i]?=some byte →
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+12+i)))=byte) := by
  obtain ⟨actual,error,actualFound,_,base,_,window⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have length := congrArg List.length window
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at length
  have imageBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have relative : target+12-image.layout.codeStart=target-image.layout.codeStart+12 := by omega
  have literal : NativeSourceLiteralLoaded image machine.arch (target+12) [0x88,0x3d,0x96,0xc3] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa only [relative,List.length_cons,List.length_nil] using window) code
  refine ⟨by omega,?_⟩
  intro i byte selected
  rw [cs]
  exact literal i byte selected
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read22_nul_code
