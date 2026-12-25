import SlispCompiler.Correctness.FullImageFreshGcFinalHeap

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 3000000

/-- Every compiled static data byte is below the initial heap frontier or in
the two boundary words, leaving the later scratch allocation interval free. -/
theorem fullCompile_dataHeapRange {text : String} {image : Image}
    (compiled : Full.compile text = .ok image) :
    ∀ offset byte, (offset,byte) ∈ image.dataBytes →
      offset < 32768+4*image.initialHeap.size ∨ 65532 ≤ offset := by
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
      have heapEq : image.initialHeap = source.initialHeap :=
        (compileImage_shape compiled).2.2.2.2.1
      rw [compileImage_dataShape compiled]
      intro offset byte member
      simp only [List.mem_append] at member
      rcases member with (pinned | sourceMember) | boundary
      · left
        have bound := byteWriteMap_offset_lt pinned
        simp [Binary.size] at bound
        omega
      · left
        have bounds := prepared.dataRange (offset,byte) sourceMember
        rw [heapEq]
        rcases bounds with low | high <;> omega
      · right
        have lower := (boundaryDataWrites_range boundary).1
        omega

/-- A separated scratch word preserves the actual compiler data image,
including its initial heap bytes. -/
theorem DataBytesLoaded.fullImage_scratch_word_frame
    {text : String} {image : Image} {before after : State} {offset value : Word}
    (compiled : Full.compile text = .ok image)
    (loaded : DataBytesLoaded image before)
    (ds : before.segments .ds = 0x7c0)
    (lower : 32768+4*image.initialHeap.size ≤ offset.toNat)
    (upper : offset.toNat+1 < 65532)
    (memory : after.memory = write16 before.memory
      (physical (before.segments .ds) offset) value) :
    DataBytesLoaded image after := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro i byte member
  have iBound := addresses.dataOffsets i byte member
  have range := fullCompile_dataHeapRange compiled i byte member
  have dataNat : (physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 i)).toNat = 31744+i := by
    rw [addresses.dataSegment]
    change (physical (0x7c0 : Word) (BitVec.ofNat 16 i)).toNat = 31744+i
    rw [physical_boot_toNat]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt iBound]
  have wordNat : (physical (before.segments .ds) offset).toNat = 31744+offset.toNat := by
    rw [ds,physical_boot_toNat]
  have nextNat : (physical (before.segments .ds) offset+1).toNat =
      31745+offset.toNat := by
    rw [address_next_toNat (by rw [wordNat]; omega),wordNat]
    omega
  rw [memory,write16_frame (p := physical (BitVec.ofNat 16 image.layout.segment)
    (BitVec.ofNat 16 i)) (by
      intro same
      have eq := congrArg BitVec.toNat same
      rw [dataNat,wordNat] at eq
      rcases range with low | high <;> omega) (by
      intro same
      have eq := congrArg BitVec.toNat same
      rw [dataNat,nextNat] at eq
      rcases range with low | high <;> omega)]
  exact loaded i byte member

/-- Any boot-data word is physically separated from native compiler bytes. -/
theorem CodeBytesLoaded.fullImage_data_word_frame
    {image : Image} {before after : State} {offset value : Word}
    (loaded : CodeBytesLoaded image before)
    (addresses : FullLoaderAddressFacts image)
    (ds : before.segments .ds = 0x7c0)
    (memory : after.memory = write16 before.memory
      (physical (before.segments .ds) offset) value) :
    CodeBytesLoaded image after := by
  intro i byte selected
  have separated := fullCodeAddress_stackWord_separated
    (codeOffset_lt addresses.codeBound selected) offset
  rw [memory,addresses.executionSegment,ds]
  rw [write16_frame (by simpa using separated.1) (by simpa using separated.2)]
  simpa [addresses.executionSegment] using loaded i byte selected

/-- Both actual Cons field stores preserve executable and static data bytes
when the scratch frontier lies beyond the compiler's initial heap. -/
theorem fullImageCons_byteViews
    {text : String} {image : Image} {st : State} {next : Nat}
    (compiled : Full.compile text = .ok image)
    (ds : st.segments .ds = 0x7c0) (bx : st.regs .bx = 2)
    (cx : st.regs .cx = encodeCell next) (room : next+1 < 8192)
    (staticBound : image.initialHeap.size ≤ next)
    (runtime : RuntimePatchesLoaded image st) (code : CodeBytesLoaded image st)
    (data : DataBytesLoaded image st) :
    RuntimePatchesLoaded image (cons6 st) ∧ CodeBytesLoaded image (cons6 st) ∧
      DataBytesLoaded image (cons6 st) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  have cxNat : (st.regs .cx).toNat = 32768+4*next := by
    rw [cx,encodeCell_toNat (by omega)]
  have secondNat : (st.regs .bx+st.regs .cx).toNat = 32770+4*next := by
    rw [bx,BitVec.toNat_add,cxNat]
    change (2+(32768+4*next))%65536 = 32770+4*next
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have loFirst : 32768+4*image.initialHeap.size ≤ (st.regs .cx).toNat := by
    rw [cxNat]; omega
  have hiFirst : (st.regs .cx).toNat+1 < 65532 := by rw [cxNat]; omega
  have loSecond : 32768+4*image.initialHeap.size ≤ (st.regs .bx+st.regs .cx).toNat := by
    rw [secondNat]; omega
  have hiSecond : (st.regs .bx+st.regs .cx).toNat+1 < 65532 := by
    rw [secondNat]; omega
  let first := setMemory st (write16 st.memory (consFirst st) (st.regs .di))
  have firstMemory : first.memory = write16 st.memory
      (physical (st.segments .ds) (st.regs .cx)) (st.regs .di) := rfl
  have firstDs : first.segments .ds = 0x7c0 := ds
  have runtimeFirst := runtime.data_word_frame addresses ds firstMemory
  have codeFirst := code.fullImage_data_word_frame addresses ds firstMemory
  have dataFirst := data.fullImage_scratch_word_frame compiled ds loFirst hiFirst firstMemory
  have finalMemory : (cons6 st).memory = write16 first.memory
      (physical (first.segments .ds) (st.regs .bx+st.regs .cx)) (st.regs .ax) := by
    change (cons3 st).memory = write16
      (write16 st.memory (consFirst st) (st.regs .di)) (consSecond st) (st.regs .ax)
    exact cons3_memory st
  exact ⟨runtimeFirst.data_word_frame addresses firstDs finalMemory,
    codeFirst.fullImage_data_word_frame addresses firstDs finalMemory,
    dataFirst.fullImage_scratch_word_frame compiled firstDs loSecond hiSecond finalMemory⟩

/-- The genuine finish CALL and both native guards preserve all three byte
views before the heap stores. -/
theorem FullImageGcRecursiveOwnedPost.finishGuard_byteViews
    {text : String} {image : Image} {child afterCdr : State} {h : Heap}
    {mark base next outNext count target : Nat} {root : Ptr}
    (compiled : Full.compile text = .ok image)
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr h mark base
      next outNext count root)
    (ss : child.segments .ss = 0x7c0)
    (upper : (child.regs .sp).toNat+3 < 32768)
    (entry : afterCdr.ip = BitVec.ofNat 16 320) :
    RuntimePatchesLoaded image (fullImageGcFinishConsAfterHeapSkip afterCdr target) ∧
      CodeBytesLoaded image (fullImageGcFinishConsAfterHeapSkip afterCdr target) ∧
      DataBytesLoaded image (fullImageGcFinishConsAfterHeapSkip afterCdr target) := by
  have childUpper := upper
  have floor := owned.entryStackFloor
  have spNat : (afterCdr.regs .sp).toNat = (child.regs .sp).toNat+2 := by
    rw [owned.post.sp]
    change ((child.regs .sp).toNat+2)%65536 = (child.regs .sp).toNat+2
    exact Nat.mod_eq_of_lt (by omega)
  have ssAfter : afterCdr.segments .ss = 0x7c0 := by rw [owned.post.segments]; exact ss
  have upperAfter : (afterCdr.regs .sp).toNat+1 < 32768 := by rw [spNat]; omega
  have layout : FullImageDataStackWordLayout afterCdr (afterCdr.regs .sp) :=
    ⟨owned.post.staged.ds,ssAfter,by rw [spNat]; omega,upperAfter⟩
  have runtime := owned.post.runtimeWrites.fullImage_stack_store compiled
    (offset := afterCdr.regs .sp) (value := BitVec.ofNat 16 324) ssAfter upperAfter
  have code := owned.post.nativeCode.fullImage_stack_store compiled
    (offset := afterCdr.regs .sp) (value := BitVec.ofNat 16 324) ssAfter upperAfter
  have data := owned.dataBytes.fullImage_stack_store compiled
    (offset := afterCdr.regs .sp) (value := BitVec.ofNat 16 324) layout
    (by rw [spNat]; omega)
  have memory : (fullImageGcFinishConsAfterHeapSkip afterCdr target).memory =
      (storeWord afterCdr .ss (afterCdr.regs .sp) (BitVec.ofNat 16 324)).memory := by
    rw [fullImageGcFinishConsFrame_memory,gc_finish_call_memory afterCdr entry]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro i byte selected; rw [memory]; exact runtime i byte selected
  · intro i byte selected; rw [memory]; exact code i byte selected
  · intro i byte selected; rw [memory]; exact data i byte selected

/-- Static image and executable bytes survive through actual allocation and
adjustment.  The initial-image frontier bound is an explicit numeric resource,
not an assumed successful continuation or a memory-frame oracle. -/
theorem FullImageGcRecursiveOwnedPost.finishAdjusted_byteViews
    {text : String} {image : Image} {afterCar child afterCdr : State} {src heap outHeap : Heap}
    {mark base next outNext count target : Nat} {carRoot cdr cdrRoot : Ptr}
    (compiled : Full.compile text = .ok image)
    (transport : FullImageGcCdrRawTransport image afterCar child src heap mark
      base next carRoot cdr)
    (owned : FullImageGcRecursiveOwnedPost image child afterCdr outHeap mark base
      next outNext count cdrRoot)
    (staticBound : image.initialHeap.size ≤ outNext) :
    RuntimePatchesLoaded image
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))) ∧
    CodeBytesLoaded image
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))) ∧
    DataBytesLoaded image
      (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip afterCdr target))) := by
  let start := fullImageGcFinishConsAfterHeapSkip afterCdr target
  have entry : afterCdr.ip = BitVec.ofNat 16 320 :=
    owned.post.returned.trans transport.entry.returnAddress
  have stage : StagedHeap start outHeap mark base outNext :=
    owned.finishGuard_staged transport.entry.stackSegment transport.savedCarUpper entry
  have bx : start.regs .bx = 2 := by
    rw [show start.regs = (gcFinish2 afterCdr).regs from
      fullImageGcFinishConsFrame_registers afterCdr target,gc_finish_entry_regs]
    exact (owned.post.registers .bx (by decide) (by decide) (by decide) (by decide)).trans
      transport.bx
  have beforeViews := owned.finishGuard_byteViews compiled transport.entry.stackSegment
    transport.savedCarUpper entry (target := target)
  have views := fullImageCons_byteViews compiled stage.ds bx stage.frontier owned.heapRoom
    staticBound beforeViews.1 beforeViews.2.1 beforeViews.2.2
  refine ⟨?_,?_,?_⟩
  · intro i byte selected; rw [gc_adjust_memory]; exact views.1 i byte selected
  · intro i byte selected; rw [gc_adjust_memory]; exact views.2.1 i byte selected
  · intro i byte selected; rw [gc_adjust_memory]; exact views.2.2 i byte selected

#print axioms SlispCompiler.Correctness.fullCompile_dataHeapRange
#print axioms SlispCompiler.Correctness.DataBytesLoaded.fullImage_scratch_word_frame
#print axioms SlispCompiler.Correctness.CodeBytesLoaded.fullImage_data_word_frame
#print axioms SlispCompiler.Correctness.fullImageCons_byteViews
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.finishGuard_byteViews
#print axioms SlispCompiler.Correctness.FullImageGcRecursiveOwnedPost.finishAdjusted_byteViews
end SlispCompiler.Correctness
