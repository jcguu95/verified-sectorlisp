import SlispCompiler.Correctness.CompilerLoaderBridge
import SlispCompiler.Correctness.CompilerInvariant
import SlispCompiler.Correctness.PinnedDataInvariant
import SlispCompiler.Correctness.RuntimePatchBounds
import SlispCompiler.Correctness.SymbolBytesInvariant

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

theorem validateFullHeapCapacity_bound {source : Image} {layout : Layout}
    (validated : Full.validateFullHeapCapacity source layout = .ok ()) :
    pointerWord (.cell source.initialHeap.size) < layout.heapLimit-4 := by
  by_cases full : pointerWord (.cell source.initialHeap.size) ≥ layout.heapLimit-4
  · simp [Full.validateFullHeapCapacity, full] at validated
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

theorem compileImage_heapCapacity {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    pointerWord (.cell source.initialHeap.size) < source.layout.heapLimit-4 := by
  let layout := {source.layout with codeLimit := 65536}
  change (Full.validateFullLayout layout >>= fun _ =>
    Full.validateFullPointers source >>= fun _ =>
    Full.validateFullSourceData source.dataBytes >>= fun _ =>
    Full.validateFullSegments layout 0x2000 >>= fun _ =>
    Full.validateFullHeapCapacity source layout >>= fun _ => _) = .ok image at compiled
  have capacityValidated : Full.validateFullHeapCapacity source layout = .ok () := by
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
        | ok value =>
          cases value
          rw [dataResult] at compiled
          cases segmentResult : Full.validateFullSegments layout 0x2000 with
          | error failure => rw [segmentResult] at compiled; cases compiled
          | ok value =>
            cases value
            rw [segmentResult] at compiled
            cases capacityResult : Full.validateFullHeapCapacity source layout with
            | error failure => rw [capacityResult] at compiled; cases compiled
            | ok value => cases value; rfl
  simpa [layout] using validateFullHeapCapacity_bound capacityValidated

def CompileImageRuntimeShape (image : Image) : Prop :=
  ∃ runtime : Array Nat, runtime.size = 471 ∧
    image.runtimeCode = runtime.toList.zipIdx.map
      (fun (byte,index) => (index,BitVec.ofNat 8 byte))

/-- The runtime bytes retain their provenance from the labels assembled into
    the same output image.  This stronger shape is needed for pointwise patch
    certificates; size and list shape alone do not determine patched bytes. -/
def CompileImageRuntimeBuiltShape (image : Image) : Prop :=
  ∃ runtime : Array Nat,
    Full.buildRuntime image.labels = .ok runtime ∧
    runtime.size = 471 ∧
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

theorem buildRuntimeAndSymbolError_built_satisfies (labels : List (Nat × Nat)) :
    ResultSatisfies (Full.buildRuntimeAndSymbolError labels) (fun output =>
      ∃ runtime : Array Nat,
        Full.buildRuntime labels = .ok runtime ∧ runtime.size = 471 ∧
        output.1.toList.zipIdx.map
          (fun (byte,index) => (index,BitVec.ofNat 8 byte)) =
        runtime.toList.zipIdx.map
          (fun (byte,index) => (index,BitVec.ofNat 8 byte))) := by
  rw [resultSatisfies_iff]
  intro output built
  exact ⟨output.1, buildRuntimeAndSymbolError_runtime built,
    buildRuntimeAndSymbolError_size built, rfl⟩

set_option maxHeartbeats 1000000 in
theorem compileImage_runtimeShape_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) CompileImageRuntimeShape := by
  simp only [Full.compileImage, resultSatisfies_bind, resultSatisfies_pure,
    resultSatisfies_true,
    CompileImageRuntimeShape,
    buildRuntimeAndSymbolError_shape_satisfies]

theorem compileImage_runtimeShape {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    CompileImageRuntimeShape image := by
  exact resultSatisfies_of_eq_ok
    (compileImage_runtimeShape_satisfies source) compiled

set_option maxHeartbeats 1000000 in
theorem compileImage_runtimeBuiltShape_satisfies (source : Image) :
    ResultSatisfies (Full.compileImage source) CompileImageRuntimeBuiltShape := by
  simp only [Full.compileImage, resultSatisfies_bind, resultSatisfies_pure,
    resultSatisfies_true,
    CompileImageRuntimeBuiltShape,
    buildRuntimeAndSymbolError_built_satisfies]

theorem compileImage_runtimeBuiltShape {source image : Image}
    (compiled : Full.compileImage source = .ok image) :
    CompileImageRuntimeBuiltShape image := by
  exact resultSatisfies_of_eq_ok
    (compileImage_runtimeBuiltShape_satisfies source) compiled

/-- An exact runtime shape plus the loader's list-level invariant supplies a
    total pointwise view of all actual post-patch runtime bytes. -/
theorem patchedRuntimeCodeLoaded_of_shape {image : Image} {machine : State}
    (shape : CompileImageRuntimeShape image)
    (loaded : RuntimePatchesLoaded image machine) :
    PatchedRuntimeCodeLoaded image machine := by
  obtain ⟨runtime,size,runtimeEq⟩ := shape
  let byte : Nat → Byte := fun offset =>
    BitVec.ofNat 8 ((runtime.toList[offset]?).getD 0)
  have member : ∀ offset, offset < 471 →
      (offset,byte offset) ∈ image.runtimeCode := by
    intro offset bound
    rw [runtimeEq]
    have listBound : offset < runtime.toList.length := by
      simpa [size] using bound
    have selected := List.getElem?_eq_getElem listBound
    have zipped : (runtime.toList[offset],offset) ∈ runtime.toList.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.2 selected
    apply List.mem_map.2
    refine ⟨(runtime.toList[offset],offset),zipped,?_⟩
    apply Prod.ext
    · rfl
    · change BitVec.ofNat 8 runtime.toList[offset] =
        BitVec.ofNat 8 ((runtime.toList[offset]?).getD 0)
      rw [selected]
      rfl
  exact ⟨byte,member,
    fun offset bound => loaded offset (byte offset) (member offset bound)⟩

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
    resultSatisfies_true,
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

structure PreparedSourceFacts (source : Image) : Prop where
  dataSegment : source.layout.segment = 0x7c0
  heapLimit : source.layout.heapLimit = 65532
  dataUnique : OffsetUnique source.dataBytes
  dataRange : ∀ write, write ∈ source.dataBytes →
    write.1 < 32768 ∨
      (32768 ≤ write.1 ∧ write.1 < 32768 + 4 * source.initialHeap.size)
  dataStackRange : ∀ write, write ∈ source.dataBytes →
    write.1 < 4096 ∨ 32768 ≤ write.1

theorem symbolBytes_post_satisfies (program : Program) (layout : Layout) :
    ResultSatisfies (symbolBytes program layout) (fun writes =>
      OffsetUnique writes ∧
        ∀ write, write ∈ writes → write.1 < layout.symbolLimit) := by
  rw [resultSatisfies_iff]
  intro writes success
  exact symbolBytes_post success

theorem preparedSourceFacts_of_success {program : Program} {source : Image}
    {symbols : List (Nat × Byte)} {heap : Array Cell} {root : Ptr}
    (compiled : SlispCompiler.compile program = .ok source)
    (written : symbolBytes program source.layout = .ok symbols) :
    PreparedSourceFacts {source with
      initialHeap := heap
      sourceRoot := root
      dataBytes := symbols ++ Full.heapDataBytes 32768 heap} := by
  have layoutEq := compile_layout compiled
  have symbolFacts := symbolBytes_post written
  constructor
  · simp [layoutEq]
  · simp [layoutEq]
  · apply OffsetUnique.append symbolFacts.1
      (heapDataBytes_offsetUnique 32768 heap)
    exact offsetDisjoint_of_ranges
      (fun write member => by
        have := symbolFacts.2 write member
        simp [layoutEq] at this
        omega)
      (fun write member => (heapDataBytes_range member).1)
  · intro write member
    simp only [List.mem_append] at member
    rcases member with symbolMember | heapMember
    · left
      have := symbolFacts.2 write symbolMember
      simp [layoutEq] at this
      omega
    · right
      exact heapDataBytes_range heapMember
  · intro write member
    simp only [List.mem_append] at member
    rcases member with symbolMember | heapMember
    · left
      have := symbolFacts.2 write symbolMember
      simp [layoutEq] at this
      omega
    · right
      exact (heapDataBytes_range heapMember).1

theorem prepareCompiledSource_facts_satisfies
    (program : Program) (root : Ptr) (heap : Array Cell) :
    ResultSatisfies (Full.prepareCompiledSource program root heap)
      PreparedSourceFacts := by
  simp only [Full.prepareCompiledSource, resultSatisfies_bind,
    resultSatisfies_pure]
  rw [resultSatisfies_iff]
  intro source compiled
  rw [resultSatisfies_iff]
  intro symbols written
  exact preparedSourceFacts_of_success compiled written

theorem prepareWithSymbols_facts_satisfies (text : String) (initial : SymbolTable) :
    ResultSatisfies (Full.prepareWithSymbols text initial) PreparedSourceFacts := by
  simp only [Full.prepareWithSymbols, resultSatisfies_bind,
    resultSatisfies_true, resultSatisfies_ite,
    prepareCompiledSource_facts_satisfies, implies_true, and_true]

theorem fullCompileSourceFacts_of_prepared {source : Image}
    (prepared : PreparedSourceFacts source)
    (capacity : pointerWord (.cell source.initialHeap.size) <
      source.layout.heapLimit-4) :
    FullCompileSourceFacts source where
  dataSegment := prepared.dataSegment
  dataUnique := prepared.dataUnique
  dataBelowBoundary write member := by
    rcases prepared.dataRange write member with symbolRange | heapRange
    · omega
    · simp [pointerWord, prepared.heapLimit] at capacity
      omega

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

/-- The complete compiler data image leaves the concrete stack half-open
interval `[4096,32768)` empty.  This is retained compiler provenance: it is
not inferred from a successful execution history or from CS=SS. -/
theorem fullCompile_dataStackRange {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∀ offset byte, (offset,byte) ∈ image.dataBytes →
      offset < 4096 ∨ 32768 ≤ offset := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure =>
      rw [preparedResult] at compiled
      cases compiled
  | ok source =>
      rw [preparedResult] at compiled
      have prepared := resultSatisfies_of_eq_ok
        (result := Full.prepareWithSymbols text Full.initialSymbols)
        (output := source) (post := PreparedSourceFacts)
        (prepareWithSymbols_facts_satisfies text Full.initialSymbols)
        preparedResult
      rw [compileImage_dataShape compiled]
      intro offset byte member
      simp only [List.mem_append] at member
      rcases member with (pinned | sourceMember) | boundary
      · left
        have bound := byteWriteMap_offset_lt pinned
        simp [Binary.size] at bound
        omega
      · exact prepared.dataStackRange (offset,byte) sourceMember
      · right
        have lower := (boundaryDataWrites_range boundary).1
        omega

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

theorem compileWithSymbols_loaderCertificate {text : String}
    {initial : SymbolTable} {image : Image}
    (compiled : Full.compileWithSymbols text initial = .ok image) :
    FullCompilerLoaderCertificate image := by
  change (Full.prepareWithSymbols text initial >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text initial with
  | error failure => rw [preparedResult] at compiled; cases compiled
  | ok source =>
    rw [preparedResult] at compiled
    have prepared := resultSatisfies_of_eq_ok
      (result := Full.prepareWithSymbols text initial) (output := source)
      (post := PreparedSourceFacts)
      (prepareWithSymbols_facts_satisfies text initial) preparedResult
    have facts := fullCompileSourceFacts_of_prepared prepared
      (compileImage_heapCapacity compiled)
    exact compileImage_loaderCertificate facts compiled

theorem fullCompile_loaderCertificate {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    FullCompilerLoaderCertificate image := by
  exact compileWithSymbols_loaderCertificate compiled

theorem fullCompile_runtimeShape {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    CompileImageRuntimeShape image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_runtimeShape compiled

theorem fullCompile_runtimeBuiltShape {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    CompileImageRuntimeBuiltShape image := by
  change (Full.prepareWithSymbols text Full.initialSymbols >>= Full.compileImage) =
    .ok image at compiled
  cases preparedResult : Full.prepareWithSymbols text Full.initialSymbols with
  | error failure => rw [preparedResult] at compiled; contradiction
  | ok source =>
    rw [preparedResult] at compiled
    exact compileImage_runtimeBuiltShape compiled

theorem compiledLoaderInvariantCorrect : CompiledLoaderInvariantCorrect :=
  compiledLoaderInvariantCorrect_of_certificateProvider
    (fun _ _ compiled => fullCompile_loaderCertificate compiled)

theorem loaderCorrect : LoaderCorrect :=
  loaderCorrect_of_certificateProvider
    (fun _ _ compiled => fullCompile_loaderCertificate compiled)

/-- The actual BIOS loader places the certified native entry prefix at the
    compiler-selected CS:IP for every successful full compilation. -/
theorem fullCompile_loadBiosImage_nativeEntry {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    NativeEntryBytesLoaded image (loadBiosImage image) := by
  have loaded := loaderCorrect text image compiled
  exact fullCompile_nativeEntryLoaded compiled loaded.2.2.2.2.2.2.1

/-- The actual loader exposes all 471 post-patch runtime bytes without
    identifying them with the unpatched historical binary. -/
theorem fullCompile_loadBiosImage_patchedRuntime {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    PatchedRuntimeCodeLoaded image (loadBiosImage image) := by
  have loaded := loaderCorrect text image compiled
  exact patchedRuntimeCodeLoaded_of_shape (fullCompile_runtimeShape compiled)
    loaded.2.2.2.2.2.2.2.1

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.compileImage_codeStart
#print axioms SlispCompiler.Correctness.compileImage_runtimeUnique
#print axioms SlispCompiler.Correctness.compileImage_runtimeBeforeCode
#print axioms SlispCompiler.Correctness.fullCompile_dataStackRange
#print axioms SlispCompiler.Correctness.compileImage_loaderCertificate
#print axioms SlispCompiler.Correctness.fullCompile_loaderCertificate
#print axioms SlispCompiler.Correctness.compiledLoaderInvariantCorrect
#print axioms SlispCompiler.Correctness.loaderCorrect
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_nativeEntry
#print axioms SlispCompiler.Correctness.fullCompile_loadBiosImage_patchedRuntime
#print axioms SlispCompiler.Correctness.fullCompile_runtimeBuiltShape
