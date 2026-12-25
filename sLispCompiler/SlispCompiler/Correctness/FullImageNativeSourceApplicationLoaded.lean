import SlispCompiler.Correctness.FullImageNativeSourceApplicationLiteralProvenance
import SlispCompiler.Correctness.FullImageNativeSourceApplicationRelocationProvenance
import SlispCompiler.Correctness.FullImageNativeSourceTailCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000

/- All original native application literals and relocations are extracted
from actual compiled bytes in memory. Aided by Muse Spark and Codex. -/
theorem fullCompile_native_source_application_loaded
    {text : String} {image : Image} {st : State} {node site : Nat} {head tail : Ptr}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (original : image.initialHeap.toList[node]?=some (head,tail))
    (notQuote : (head == .atom 12)=false) (notCond : (head == .atom 18)=false)
    (code : CodeBytesLoaded image st) (found : lookupLabel image.labels (1000+node)=.ok site) :
    site+58≤65536 ∧
      NativeSourceLiteralLoaded image st (site+37) ([0x52,0x51,0x50,0xbf]++wordBytes (pointerWord tail)) ∧
      NativeSourceLiteralLoaded image st (site+43) ([0xe8]++relativeBytes 223 (site+46)) ∧
      NativeSourceLiteralLoaded image st (site+46) ([0x89,0xc6,0x58,0xb8]++wordBytes (pointerWord head)) ∧
      NativeSourceLiteralLoaded image st (site+52) ([0xe8]++relativeBytes 334 (site+55)) ∧
      NativeSourceLiteralLoaded image st (site+55) ([0xe9]++relativeBytes 448 (site+58)) := by
  obtain ⟨literalSite,literalFound,literalBase,prefixWindow,middleWindow⟩ :=
    fullCompile_nativeSourceApplicationLiteral compiled node head tail nodeBound original notQuote notCond
  obtain ⟨relocationSite,relocationFound,relocationBase,evlisWindow,applyWindow,gcWindow⟩ :=
    fullCompile_nativeSourceApplicationRelocation compiled node head tail nodeBound original notQuote notCond
  have literalSame : literalSite=site := by rw [found] at literalFound;exact (Except.ok.inj literalFound).symm
  have relocationSame : relocationSite=site := by rw [found] at relocationFound;exact (Except.ok.inj relocationFound).symm
  subst literalSite;subst relocationSite
  have bound : site+58≤65536 := by
    have length := congrArg List.length gcWindow
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    simp [relativeBytes,wordBytes] at length
    omega
  exact ⟨bound,
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes] using prefixWindow) code,
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relativeBytes,wordBytes] using evlisWindow) code,
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [wordBytes] using middleWindow) code,
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relativeBytes,wordBytes] using applyWindow) code,
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relativeBytes,wordBytes] using gcWindow) code⟩

end SlispCompiler.Correctness
