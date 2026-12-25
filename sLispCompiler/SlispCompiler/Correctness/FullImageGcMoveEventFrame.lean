import SlispCompiler.Correctness.FullImageGcEventQuiet
import SectorLisp.X86.GcCollection

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Protected resources of the actual relocation endpoint. The memory
footprint is exactly the bounded destination of REP; every stack word below
the heap is preserved, including the next caller's words. -/
structure FullImageGcMoveEventFrame (before final : ArchitecturalState) (mark count : Nat) : Prop where
  segments : final.segments = before.segments
  direction : final.flags.direction = before.flags.direction
  registers : ∀ r : Reg, r ≠ .cx → r ≠ .dx → r ≠ .di → r ≠ .si → r ≠ .sp → final.regs r = before.regs r
  outsideBytes : ∀ p : Address, p.toNat < 64512+4*mark ∨ 64512+4*(mark+count) ≤ p.toNat →
    final.memory p = before.memory p
  callerWords : ∀ offset : Word, offset.toNat+1 < 32768 →
    SectorLisp.X86.loadWord final .ss offset = SectorLisp.X86.loadWord before .ss offset

/-- The event construction's exact architecture equality transfers existing
REP write/register/segment frames to the SAME state; no alternate execution
or expected caller-word value is an input. -/
theorem fullImageGc_move_event_frame_of_arch {before final : ArchitecturalState}
    {h : Heap} {mark base count : Nat}
    (arch : final = SectorLisp.X86.gcMove4 (SectorLisp.X86.gcMovePrep4 before))
    (heap : SectorLisp.X86.StagedHeap before h mark base (base+count))
    (es : before.segments .es = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (forward : before.flags.direction = false)
    (si : before.regs .si = SectorLisp.X86.encodeCell base)
    (dx : before.regs .dx = SectorLisp.X86.encodeCell mark) : FullImageGcMoveEventFrame before final mark count := by
  have segments : final.segments = before.segments := by rw [arch]; exact SectorLisp.X86.gc_move_segments before
  have outside : ∀ p : Address, p.toNat < 64512+4*mark ∨ 64512+4*(mark+count) ≤ p.toNat →
      final.memory p = before.memory p := by
    intro p bound
    rw [arch]
    exact SectorLisp.X86.gc_move_heap_byte_frame heap es forward si dx bound
  refine ⟨segments,?_,?_,outside,?_⟩
  · rw [arch]; exact SectorLisp.X86.gc_move_direction before
  · intro r cx dx di si sp
    rw [arch]; exact SectorLisp.X86.gc_move_register_frame before r cx dx di si sp
  · intro offset upper
    let p := SectorLisp.X86.physical (before.segments .ss) offset
    have point : p.toNat = 31744+offset.toNat := by
      change (SectorLisp.X86.physical (before.segments .ss) offset).toNat = _
      rw [ss,SectorLisp.X86.physical_boot_toNat]
    have next : (p+1).toNat = p.toNat+1 := SectorLisp.X86.address_next_toNat (by omega)
    change SectorLisp.X86.read16 final.memory (SectorLisp.X86.physical (final.segments .ss) offset) =
      SectorLisp.X86.read16 before.memory p
    rw [segments]
    change SectorLisp.X86.read16 final.memory p = SectorLisp.X86.read16 before.memory p
    unfold SectorLisp.X86.read16
    rw [outside p (Or.inl (by omega)),outside (p+1) (Or.inl (by omega))]

end SlispCompiler.Correctness
