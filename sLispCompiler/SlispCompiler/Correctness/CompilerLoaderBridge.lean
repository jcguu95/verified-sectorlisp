import SlispCompiler.Correctness.FullCompileDataInvariant
import SlispCompiler.Correctness.LoaderConsistency

namespace SlispCompiler.Correctness

open SectorLisp.X86

/-- Offset-level uniqueness implies the functional-write property used by the
    loader composition theorem. -/
theorem writesConsistent_of_offsetUnique {writes : List (Nat × Byte)}
    (unique : OffsetUnique writes) : WritesConsistent writes := by
  intro offset first second firstMember secondMember
  exact unique.byte_eq firstMember secondMember

/-- Compact compiler-output certificate for the complete loader invariant.
    Each field is a postcondition of successful full-image construction, not
    an assumption about the executable loader. -/
structure FullCompilerLoaderCertificate (image : Image) : Prop where
  addresses : FullLoaderAddressFacts image
  dataUnique : OffsetUnique image.dataBytes
  runtimeUnique : OffsetUnique image.runtimeCode
  codeStart : 471 ≤ image.layout.codeStart
  runtimeBeforeCode : ∀ offset byte, (offset,byte) ∈ image.runtimeCode →
    offset < 471

theorem FullCompilerLoaderCertificate.writeFacts {image : Image}
    (certificate : FullCompilerLoaderCertificate image) :
    FullLoaderWriteFacts image where
  addresses := certificate.addresses
  dataConsistent := writesConsistent_of_offsetUnique certificate.dataUnique
  runtimeConsistent := writesConsistent_of_offsetUnique certificate.runtimeUnique
  codeStart := certificate.codeStart
  runtimeBeforeCode := certificate.runtimeBeforeCode

/-- The compiler certificate discharges every register-independent loader
    memory obligation in one step. -/
theorem FullCompilerLoaderCertificate.loaderInvariant {image : Image}
    (certificate : FullCompilerLoaderCertificate image) :
    LoaderImageInvariant image := by
  apply loaderImageInvariant_of_fullAddressFacts image certificate.addresses
  exact loadImageWritesConsistent_of_fullFacts certificate.writeFacts

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.writesConsistent_of_offsetUnique
#print axioms SlispCompiler.Correctness.FullCompilerLoaderCertificate.loaderInvariant
