import SlispCompiler.Correctness.CompilerLoaderBridge
import SlispCompiler.Correctness.CompilerInvariant
import SlispCompiler.Correctness.PinnedDataInvariant
import SlispCompiler.Correctness.RuntimePatchBounds

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-! Postconditions extracted from the successful guards of `Full.compileImage`.
These are kept separate from the final loader certificate so that the
imperative write loops can be normalized independently. -/

theorem validateFullLayout_codeStart {layout : Layout}
    (validated : Full.validateFullLayout layout = .ok ()) :
    471 ≤ layout.codeStart := by
  by_cases below : layout.codeStart < 471
  · simp [Full.validateFullLayout, below] at validated
  · omega

theorem validateFullSourceData_offsets {data : List (Nat × Byte)}
    (validated : Full.validateFullSourceData data = .ok ()) :
    ∀ offset byte, (offset,byte) ∈ data → offset < 65536 := by
  induction data with
  | nil => simp
  | cons write rest ih =>
    rcases write with ⟨offset,byte⟩
    by_cases outside : 65536 ≤ offset
    · simp [Full.validateFullSourceData, outside] at validated
    · by_cases mismatch : offset < 471 ∧
          byte.toNat ≠ Binary.bytes[offset]?.getD 0
      · simp [Full.validateFullSourceData, outside, mismatch] at validated
      · have tail : Full.validateFullSourceData rest = .ok () := by
          simpa [Full.validateFullSourceData, outside, mismatch] using validated
        intro selected value member
        simp only [List.mem_cons] at member
        rcases member with member | member
        · have fields := Prod.mk.inj member
          rw [fields.1]
          exact Nat.lt_of_not_ge outside
        · exact ih tail selected value member

theorem pinnedByte_eq {offset : Nat} {byte : Byte} (bound : offset < 471)
    (equal : byte.toNat = Binary.bytes[offset]?.getD 0) :
    byte = BitVec.ofNat 8 (Option.getD ((Binary.bytes.take 471)[offset]?) 0) := by
  have lengthBound : offset < Binary.bytes.length := by
    rw [Binary.size]
    omega
  have selected := List.getElem?_eq_getElem lengthBound
  have range := Binary.byte_range Binary.bytes[offset]
    (List.getElem_mem lengthBound)
  apply BitVec.eq_of_toNat_eq
  simpa [bound, selected, Nat.mod_eq_of_lt range] using equal

theorem validateFullSourceData_agreement {data : List (Nat × Byte)}
    (validated : Full.validateFullSourceData data = .ok ()) :
    IndexedByteAgreement (Binary.bytes.take 471) data := by
  induction data with
  | nil => simp [IndexedByteAgreement]
  | cons write rest ih =>
    rcases write with ⟨offset,byte⟩
    by_cases outside : 65536 ≤ offset
    · simp [Full.validateFullSourceData, outside] at validated
    · by_cases mismatch : offset < 471 ∧
          byte.toNat ≠ Binary.bytes[offset]?.getD 0
      · simp [Full.validateFullSourceData, outside, mismatch] at validated
      · have tail : Full.validateFullSourceData rest = .ok () := by
          simpa [Full.validateFullSourceData, outside, mismatch] using validated
        intro selected value member selectedBound
        simp only [List.mem_cons] at member
        rcases member with member | member
        · have fields := Prod.mk.inj member
          have headBound : offset < 471 := by
            rw [fields.1] at selectedBound
            simpa [Binary.size] using selectedBound
          rw [fields.1, fields.2]
          apply pinnedByte_eq
          · exact headBound
          · exact Classical.byContradiction fun unequal =>
              mismatch ⟨headBound, unequal⟩
        · exact ih tail selected value member selectedBound

theorem resultUnitBind_eq_ok_left {first : Result Unit} {next : Unit → Result α}
    {output : α} (success : first >>= next = .ok output) : first = .ok () := by
  cases first with
  | error failure => cases success
  | ok value => cases value; rfl

def FullSourceDataValidated (source : Image) : Prop :=
  (∀ offset byte, (offset,byte) ∈ source.dataBytes → offset < 65536) ∧
  IndexedByteAgreement (Binary.bytes.take 471) source.dataBytes

theorem compileImage_sourceDataValidated {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    FullSourceDataValidated source := by
  let layout := {source.layout with codeLimit := 65536}
  change (Full.validateFullLayout layout >>= fun _ =>
    Full.validateFullPointers source >>= fun _ =>
    Full.validateFullSourceData source.dataBytes >>= fun _ => _) = .ok image at compiled
  have dataValidated : Full.validateFullSourceData source.dataBytes = .ok () := by
    cases layoutResult : Full.validateFullLayout layout with
    | error failure => rw [layoutResult] at compiled; cases compiled
    | ok value =>
      cases value
      rw [layoutResult] at compiled
      cases pointerResult : Full.validateFullPointers source with
      | error failure => rw [pointerResult] at compiled; cases compiled
      | ok value =>
        cases value
        rw [pointerResult] at compiled
        cases dataResult : Full.validateFullSourceData source.dataBytes with
        | error failure => rw [dataResult] at compiled; cases compiled
        | ok value => cases value; rfl
  exact ⟨validateFullSourceData_offsets dataValidated,
    validateFullSourceData_agreement dataValidated⟩

def CompileImageRuntimeShape (image : Image) : Prop :=
  ∃ runtime : Array Nat, runtime.size = 471 ∧
    image.runtimeCode = runtime.toList.zipIdx.map
      (fun (byte,index) => (index,BitVec.ofNat 8 byte))

theorem buildRuntime_size_satisfies (labels : List (Nat × Nat)) :
    ResultSatisfies (Full.buildRuntime labels) (fun runtime => runtime.size = 471) := by
  rw [resultSatisfies_iff]
  intro runtime built
  exact buildRuntime_size built

theorem buildRuntimeAndSymbolError_size_satisfies (labels : List (Nat × Nat)) :
    ResultSatisfies (Full.buildRuntimeAndSymbolError labels)
      (fun output => output.1.size = 471) := by
  rw [resultSatisfies_iff]
  intro output built
  exact buildRuntimeAndSymbolError_size built

theorem buildRuntimeAndSymbolError_shape_satisfies (labels : List (Nat × Nat)) :
    ResultSatisfies (Full.buildRuntimeAndSymbolError labels) (fun output =>
      ∃ runtime : Array Nat, runtime.size = 471 ∧
        output.1.toList.zipIdx.map
          (fun (byte,index) => (index,BitVec.ofNat 8 byte)) =
        runtime.toList.zipIdx.map
          (fun (byte,index) => (index,BitVec.ofNat 8 byte))) := by
  rw [resultSatisfies_iff]
  intro output built
  exact ⟨output.1, buildRuntimeAndSymbolError_size built, rfl⟩

set_option maxHeartbeats 1000000 in
theorem compileImage_runtimeShape_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) CompileImageRuntimeShape := by
  simp only [Full.compileImage, resultSatisfies_bind, resultSatisfies_pure,
    resultSatisfies_true, resultSatisfies_ite, implies_true, and_true,
    CompileImageRuntimeShape,
    buildRuntimeAndSymbolError_shape_satisfies]

theorem compileImage_runtimeShape {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    CompileImageRuntimeShape image := by
  exact resultSatisfies_of_eq_ok
    (compileImage_runtimeShape_satisfies source) compiled

theorem compileImage_runtimeUnique {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    OffsetUnique image.runtimeCode := by
  obtain ⟨runtime,size,runtimeEq⟩ := compileImage_runtimeShape compiled
  rw [runtimeEq]
  simpa [indexedByteWrites] using
    (indexedByteWrites_offsetUnique runtime.toList)

theorem compileImage_runtimeBeforeCode {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    ∀ offset byte, (offset,byte) ∈ image.runtimeCode → offset < 471 := by
  obtain ⟨runtime,size,runtimeEq⟩ := compileImage_runtimeShape compiled
  rw [runtimeEq]
  intro offset byte member
  have bound := arrayByteWriteMap_offset_lt member
  omega

def CompileImageDataShape (source image : Image) : Prop :=
  image.dataBytes = indexedByteWrites (Binary.bytes.take 471) ++
    source.dataBytes ++
    Full.boundaryDataWrites source.layout.stackBottom source.layout.heapLimit

theorem compileImage_dataShape_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) (CompileImageDataShape source) := by
  simp only [Full.compileImage, resultSatisfies_bind, resultSatisfies_pure,
    resultSatisfies_true, resultSatisfies_ite, implies_true, and_true,
    CompileImageDataShape, indexedByteWrites]

theorem compileImage_dataShape {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    CompileImageDataShape source image := by
  exact resultSatisfies_of_eq_ok
    (compileImage_dataShape_satisfies source) compiled

structure FullCompileSourceFacts (source : Image) : Prop where
  dataSegment : source.layout.segment = 0x7c0
  dataUnique : OffsetUnique source.dataBytes
  dataBelowBoundary : ∀ write, write ∈ source.dataBytes → write.1 < 65532

theorem compileImage_dataUnique {source image : Image}
    (facts : FullCompileSourceFacts source)
    (compiled : Full.compileImage source = .ok image) :
    OffsetUnique image.dataBytes := by
  have agreement := (compileImage_sourceDataValidated compiled).2
  have prefixUnique := pinnedSource_offsetUnique_of_agreement
    facts.dataUnique agreement
  have finalUnique := prefixUnique.appendFullBoundaryWrites
    (stackBottom := source.layout.stackBottom)
    (heapLimit := source.layout.heapLimit)
    (fun write member => by
      simp only [List.mem_append] at member
      rcases member with pinned | sourceMember
      · have bound := byteWriteMap_offset_lt pinned
        simp [Binary.size] at bound
        omega
      · exact facts.dataBelowBoundary write sourceMember)
  rw [compileImage_dataShape compiled,
    boundaryDataWrites_eq_fullBoundaryWrites]
  exact finalUnique

theorem compileImage_dataOffsets {source image : Image}
    (facts : FullCompileSourceFacts source)
    (compiled : Full.compileImage source = .ok image) :
    ∀ offset byte, (offset,byte) ∈ image.dataBytes → offset < 65536 := by
  rw [compileImage_dataShape compiled]
  intro offset byte member
  simp only [List.mem_append] at member
  rcases member with (pinned | sourceMember) | boundary
  · have bound := byteWriteMap_offset_lt pinned
    simp [Binary.size] at bound
    omega
  · exact Nat.lt_trans (facts.dataBelowBoundary (offset,byte) sourceMember)
      (by omega)
  · exact (boundaryDataWrites_range boundary).2

theorem compileImage_codeStart {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    471 ≤ image.layout.codeStart := by
  let layout := {source.layout with codeLimit := 65536}
  have validated : Full.validateFullLayout layout = .ok () := by
    change (Full.validateFullLayout layout >>= fun _ => _) = .ok image at compiled
    cases validation : Full.validateFullLayout layout with
    | error failure =>
      rw [validation] at compiled
      cases compiled
    | ok value =>
      cases value
      rfl
  have sourceBound := validateFullLayout_codeStart validated
  have shape := compileImage_shape compiled
  simpa [layout, shape.1] using sourceBound

theorem compileImage_loaderCertificate {source image : Image}
    (facts : FullCompileSourceFacts source)
    (compiled : Full.compileImage source = .ok image) :
    FullCompilerLoaderCertificate image := by
  have shape := compileImage_shape compiled
  have runtimeBefore := compileImage_runtimeBeforeCode compiled
  refine {
    addresses := {
      dataSegment := ?_
      executionSegment := executionSegment_eq_full (image := image)
        (compileImage_codeSegment compiled)
      dataOffsets := compileImage_dataOffsets facts compiled
      runtimeOffsets := fun offset byte member => by
        have := runtimeBefore offset byte member
        omega
      codeBound := by
        have bound : CompileImageCodeBound image := resultSatisfies_of_eq_ok
          (result := Full.compileImage source) (output := image)
          (post := CompileImageCodeBound)
          (compileImage_codeBound_satisfies source) compiled
        simpa [CompileImageCodeBound, shape.1] using bound }
    dataUnique := compileImage_dataUnique facts compiled
    runtimeUnique := compileImage_runtimeUnique compiled
    codeStart := compileImage_codeStart compiled
    runtimeBeforeCode := runtimeBefore }
  simpa [shape.1] using facts.dataSegment

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.compileImage_codeStart
#print axioms SlispCompiler.Correctness.compileImage_runtimeUnique
#print axioms SlispCompiler.Correctness.compileImage_runtimeBeforeCode
#print axioms SlispCompiler.Correctness.compileImage_loaderCertificate
