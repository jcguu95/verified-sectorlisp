import SlispCompiler.Correctness.FullImageKeyboardQueueCallAbi
import SectorLisp.X86.RuntimeStackRoom
import SectorLisp.X86.RuntimeSpareRep

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000

/- The actual twelve-byte keyboard frame transports the original runtime
representation and reserve. Aided by Muse Spark and Codex. -/
structure FullImageKeyboardQueueStateFrame (before out : State) : Prop where
  registers : ∀ reg, reg ≠ .ax → out.regs reg = before.regs reg
  segments : out.segments = before.segments
  flags : out.flags = before.flags
  bytes : ∀ point, FullImageKeyboardBootProtected before 6 point →
    out.memory point = before.memory point

theorem fullImage_keyboard_queue_state_frame {before : State} {world : BiosWorld}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {image : Word}
    (decoded : ArchitectureCore.decode (fetch before) = some (.interrupt 0x16, 2))
    (valid : FlagsImage before.flags image) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before)
    (rep : FullImageKeyboardQueueRep before world cursor) (layout : InterruptLayout before)
    (available : world.keys = key :: remaining) (function : readByteReg before .ah = 0)
    (bx : before.regs .bx = 2) :
    FullImageKeyboardQueueStateFrame before (fullImageKeyboardQueueReturned before image) := by
  obtain ⟨_, _, _, _, flags, _, bytes⟩ :=
    fullImage_keyboard_queue_control_return decoded valid loaded vector rep layout available function
  obtain ⟨registers, segments, _, _, _⟩ :=
    fullImage_keyboard_queue_call_abi decoded valid loaded vector rep layout available function bx
  exact ⟨registers, segments, flags, bytes⟩

private theorem keyboard_frame_heap_field {before out : State}
    (frame : FullImageKeyboardQueueStateFrame before out) (ds : before.segments .ds = 0x7c0)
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
    ⟨by rw [point]; omega, by rw [point]; omega, Or.inr (by rw [point]; omega)⟩
  have second := frame.bytes (physical (before.segments .ds) (encodeCell address + BitVec.ofNat 16 distance) + 1)
    ⟨by rw [next]; omega, by rw [next]; omega, Or.inr (by rw [next]; omega)⟩
  unfold loadWord read16
  rw [frame.segments, first, second]

theorem fullImage_keyboard_queue_runtime_frame {semantic : RuntimeEvalState} {before out : State}
    {limit reserve : Nat} (rep : RuntimeSpareRep semantic before limit)
    (room : RuntimeStackRoom semantic before limit reserve) (covered : 12 ≤ reserve)
    (frame : FullImageKeyboardQueueStateFrame before out) :
    RuntimeSpareRep semantic out limit ∧ RuntimeStackRoom semantic out limit reserve := by
  have floor := runtime_stack_room_prefix_floor room covered
  have evaluated : EvalMemoryRep semantic.eval out := by
    refine ⟨?_, ?_, (frame.registers .bp (by decide)).trans rep.runtime.evaluation.cache⟩
    · have heap := rep.runtime.evaluation.heap
      refine ⟨(congrFun frame.segments .ds).trans heap.ds, heap.capacity,
        (frame.registers .cx (by decide)).trans heap.frontier, heap.domain, heap.children, ?_⟩
      intro address car cdr defined
      have bound : address < 8192 := Nat.lt_trans (heap.domain address car cdr defined) heap.capacity
      have first := keyboard_frame_heap_field frame heap.ds room.upper bound 0 (by decide)
      have second := keyboard_frame_heap_field frame heap.ds room.upper bound 2 (by decide)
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
        exact frame.bytes _ ⟨by rw [point]; omega, by rw [point]; omega,
          Or.inl (by rw [point]; omega)⟩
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
    exact frame.bytes _ ⟨by rw [point]; omega, by rw [point]; omega, Or.inl (by rw [point]; omega)⟩
  have spare : ReaderSpareBytes out semantic.finish limit := by
    apply reader_spare_byte_frame rep.spare frame.segments
    intro offset above below
    have bounded := rep.spare.bounded
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat = 31744 + offset := by
      rw [rep.runtime.evaluation.heap.ds, physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      omega
    exact frame.bytes _ ⟨by rw [point]; omega, by rw [point]; omega, Or.inl (by rw [point]; omega)⟩
  have stack := frame.registers .sp (by decide)
  refine ⟨⟨⟨evaluated, scan⟩, spare⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stack]; exact room.lower
  · rw [stack]; exact room.upper
  · rw [stack]; exact room.spare
  · intro symbol car cdr defined
    rw [stack]; exact room.atomic symbol car cdr defined

/-- The resource postcondition is constructed at the actual keyboard return,
from initial RAM/input and the original room, without a successful-history premise. -/
theorem fullImage_keyboard_queue_resource_return {semantic : RuntimeEvalState}
    {before : State} {world : BiosWorld} {limit reserve : Nat}
    {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {image : Word}
    (decoded : ArchitectureCore.decode (fetch before) = some (.interrupt 0x16, 2))
    (valid : FlagsImage before.flags image) (loaded : FullImageKeyboardQueueCodeLoaded before)
    (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor)
    (rep : RuntimeSpareRep semantic before limit) (room : RuntimeStackRoom semantic before limit reserve)
    (covered : 12 ≤ reserve) (ss : before.segments .ss = 0x7c0)
    (available : world.keys = key :: remaining) (function : readByteReg before .ah = 0)
    (bx : before.regs .bx = 2) :
    SectorLisp.X86.BiosExecution 12 before (fullImageKeyboardQueueReturned before image) world
      {world with keys := remaining} [.keyboard key] ∧
    RuntimeSpareRep semantic (fullImageKeyboardQueueReturned before image) limit ∧
    RuntimeStackRoom semantic (fullImageKeyboardQueueReturned before image) limit reserve ∧
    FullImageKeyboardQueueRep (fullImageKeyboardQueueReturned before image)
      {world with keys := remaining} (cursor + 2) := by
  have layout : InterruptLayout before := ⟨ss, by have lower := room.lower; omega, room.upper⟩
  have frame := fullImage_keyboard_queue_state_frame decoded valid loaded vector keys layout available function bx
  have resources := fullImage_keyboard_queue_runtime_frame rep room covered frame
  obtain ⟨run, _, _, _, _, _, _⟩ :=
    fullImage_keyboard_queue_control_return decoded valid loaded vector keys layout available function
  obtain ⟨_, _, next, _, _⟩ :=
    fullImage_keyboard_queue_call_abi decoded valid loaded vector keys layout available function bx
  exact ⟨run, resources.1, resources.2, next⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_state_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_runtime_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_resource_return
