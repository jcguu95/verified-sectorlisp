import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- A charged actual scratch interval transports the full original resources.
Aided by Muse Spark and Codex. -/
structure FullImageScratchFrame (before out : State) (used : Nat) : Prop where
  cx : out.regs .cx = before.regs .cx
  bp : out.regs .bp = before.regs .bp
  sp : out.regs .sp = before.regs .sp
  bx : out.regs .bx = before.regs .bx
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  bytes : ∀ point, (point.toNat < 31744+(before.regs .sp).toNat-used ∨
    31744+(before.regs .sp).toNat ≤ point.toNat) → out.memory point = before.memory point

private theorem scratch_frame_heap_field {before out : State} {used : Nat}
    (frame : FullImageScratchFrame before out used) (ds : before.segments .ds = 0x7c0)
    (upper : (before.regs .sp).toNat + 1 < 32768)
    {address : Nat} (bound : address < 8192) (distance : Nat) (field : distance ≤ 2) :
    loadWord out .ds (encodeCell address + BitVec.ofNat 16 distance) =
      loadWord before .ds (encodeCell address + BitVec.ofNat 16 distance) := by
  have point : (physical (before.segments .ds) (encodeCell address + BitVec.ofNat 16 distance)).toNat =
      64512 + 4 * address + distance := by
    rw [ds, cellField_toNat bound distance field]
  have next : (physical (before.segments .ds) (encodeCell address + BitVec.ofNat 16 distance) + 1).toNat =
      64512 + 4 * address + distance + 1 := by
    rw [address_next_toNat (by rw [point]; omega), point]
  have first := frame.bytes (physical (before.segments .ds) (encodeCell address + BitVec.ofNat 16 distance))
    (Or.inr (by rw [point]; omega))
  have second := frame.bytes (physical (before.segments .ds) (encodeCell address + BitVec.ofNat 16 distance) + 1)
    (Or.inr (by rw [next]; omega))
  unfold loadWord read16
  rw [frame.segments, first, second]

theorem fullImage_scratch_runtime_frame {semantic : RuntimeEvalState} {before out : State}
    {limit reserve used : Nat} (rep : RuntimeSpareRep semantic before limit)
    (room : RuntimeStackRoom semantic before limit reserve) (covered : used ≤ reserve)
    (frame : FullImageScratchFrame before out used) :
    RuntimeSpareRep semantic out limit ∧ RuntimeStackRoom semantic out limit reserve := by
  have floor := runtime_stack_room_prefix_floor room covered
  have evaluated : EvalMemoryRep semantic.eval out := by
    refine ⟨?_, ?_, frame.bp.trans rep.runtime.evaluation.cache⟩
    · have heap := rep.runtime.evaluation.heap
      refine ⟨(congrFun frame.segments .ds).trans heap.ds, heap.capacity,
        frame.cx.trans heap.frontier, heap.domain, heap.children, ?_⟩
      intro address car cdr defined
      have bound : address < 8192 := Nat.lt_trans (heap.domain address car cdr defined) heap.capacity
      have first := scratch_frame_heap_field frame heap.ds room.upper bound 0 (by decide)
      have second := scratch_frame_heap_field frame heap.ds room.upper bound 2 (by decide)
      have carWord : loadWord out .ds (encodeCell address) = loadWord before .ds (encodeCell address) := by
        simpa using first
      exact ⟨carWord.trans (heap.encoded address car cdr defined).1,
        second.trans (heap.encoded address car cdr defined).2⟩
    · apply atomic_fields_frame rep.runtime.evaluation.atomic rep.runtime.evaluation.heap.ds
        (congrFun frame.segments .ds)
      · intro symbol car cdr defined distance field
        have extent := floor.2.2 symbol car cdr defined
        have bounded := (rep.runtime.evaluation.atomic symbol car cdr defined).1
        have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol + distance))).toNat =
            31744 + symbol + distance := by
          rw [rep.runtime.evaluation.heap.ds, physical_boot_toNat]
          simp only [BitVec.toNat_ofNat]
          omega
        exact frame.bytes _ (Or.inl (by rw [point]; omega))
      · intro symbol car cdr defined
        exact (rep.runtime.evaluation.atomic symbol car cdr defined).2.1
  have scan : SymbolScanRep out 0 semantic.records semantic.finish := by
    apply symbol_scan_frame rep.runtime.symbols
    intro offset bound
    rw [frame.segments]
    have bounded := rep.runtime.symbols.bounded
    have finish := rep.spare.ordered
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat = 31744 + offset := by
      rw [rep.runtime.evaluation.heap.ds, physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact frame.bytes _ (Or.inl (by rw [point]; omega))
  have spare : ReaderSpareBytes out semantic.finish limit := by
    apply reader_spare_byte_frame rep.spare frame.segments
    intro offset above below
    have bounded := rep.spare.bounded
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat = 31744 + offset := by
      rw [rep.runtime.evaluation.heap.ds, physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact frame.bytes _ (Or.inl (by rw [point]; omega))
  have stack := frame.sp
  refine ⟨⟨⟨evaluated, scan⟩, spare⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stack]; exact room.lower
  · rw [stack]; exact room.upper
  · rw [stack]; exact room.spare
  · intro symbol car cdr defined
    rw [stack]; exact room.atomic symbol car cdr defined


/-- Compiled executable bytes are above the actual boot-stack scratch. -/
theorem fullImage_scratch_compiled_code {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before out : State} {limit reserve used : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (frame : FullImageScratchFrame before out used) :
    CodeBytesLoaded image out ∧ RuntimePatchesLoaded image out ∧ PatchedRuntimeCodeLoaded image out := by
  have execution := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  have bytes (offset : Word) : out.memory (physical 0x2000 offset) = before.memory (physical 0x2000 offset) := by
    have bounded := offset.isLt
    have point : (physical 0x2000 offset).toNat = 131072+offset.toNat := by
      change (131072+offset.toNat)%1048576=131072+offset.toNat
      exact Nat.mod_eq_of_lt (by omega)
    exact frame.bytes _ (Or.inr (by rw [point]; have upper := pre.room.upper; omega))
  have native : CodeBytesLoaded image out := by
    intro index byte selected
    have original := pre.nativeCode index byte selected
    rw [execution] at original ⊢
    exact (bytes (BitVec.ofNat 16 (image.layout.codeStart+index))).trans original
  have runtime : RuntimePatchesLoaded image out := by
    intro offset byte selected
    have original := pre.runtimeWrites offset byte selected
    rw [execution] at original ⊢
    exact (bytes (BitVec.ofNat 16 offset)).trans original
  obtain ⟨byte, members, _⟩ := pre.patchedRuntime
  exact ⟨native, runtime, byte, members, fun offset bound => runtime offset (byte offset) (members offset bound)⟩

/-- Any actually charged frame retains the SAME original full-image entry. -/
theorem fullImage_scratch_execution_frame {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before out : State} {limit reserve used : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (covered : used ≤ reserve) (frame : FullImageScratchFrame before out used) :
    FullImageExecutionPre image semantic out limit reserve := by
  obtain ⟨representation, room⟩ := fullImage_scratch_runtime_frame pre.representation pre.room covered frame
  obtain ⟨native, runtime, patched⟩ := fullImage_scratch_compiled_code compiled pre frame
  exact fullImageExecutionPre_control_frame pre representation room native runtime patched frame.segments frame.bx frame.direction

/-- Read-only machine prefixes use zero scratch without imposing a DX role. -/
theorem FullImageExecutionPre.scratch_readonly {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before out : State} {limit reserve : Nat}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (memory : out.memory = before.memory) (segments : out.segments = before.segments)
    (cx : out.regs .cx = before.regs .cx) (bp : out.regs .bp = before.regs .bp)
    (sp : out.regs .sp = before.regs .sp) (bx : out.regs .bx = before.regs .bx)
    (direction : out.flags.direction = before.flags.direction) :
    FullImageExecutionPre image semantic out limit reserve :=
  fullImage_scratch_execution_frame compiled pre (used := 0) (by omega)
    ⟨cx, bp, sp, bx, segments, direction, fun point _ => congrFun memory point⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_scratch_runtime_frame
#print axioms SlispCompiler.Correctness.fullImage_scratch_compiled_code
#print axioms SlispCompiler.Correctness.fullImage_scratch_execution_frame
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.scratch_readonly
