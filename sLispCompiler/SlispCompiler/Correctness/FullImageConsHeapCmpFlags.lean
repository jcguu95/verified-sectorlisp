import SlispCompiler.Correctness.FullImageConsHeapCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Recover the boundary from the actual compiler data-byte view. -/
theorem fullCompile_cons_heap_boundary_word {text : String} {image : Image} {st : ArchitecturalState}
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image st)
    (ds : st.segments .ds = BitVec.ofNat 16 image.layout.segment) :
    fullImageConsHeapBoundaryWord st = BitVec.ofNat 16 65528 := by
  have members := fullCompile_heapBoundary_bytes compiled
  have low := data 65534 (BitVec.ofNat 8 0xf8) members.1
  have high := data 65535 (BitVec.ofNat 8 0xff) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress : SectorLisp.X86.physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65534)+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65535) := by decide
  rw [segment] at low high
  unfold fullImageConsHeapBoundaryWord fullImageConsHeapBoundaryAddress
  change SectorLisp.X86.read16 st.memory
    (SectorLisp.X86.physical (st.segments .ds) (BitVec.ofNat 16 65534)) = _
  rw [ds,segment]
  simp only [SectorLisp.X86.read16]
  rw [nextAddress,low,high]
  rfl

/-- Unsigned JA accepts equality through ZF. The real heap-boundary word,
not an expected arithmetic result, determines both admissible cases. -/
theorem fullCompile_cons_heap_cmp_returned_notAbove {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (cursor : Word) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image before.bus.machine.arch)
    (ds : before.bus.machine.arch.segments .ds = BitVec.ofNat 16 image.layout.segment)
    (room : (before.bus.machine.arch.regs .cx).toNat ≤ 65528) :
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.flags.carry = true ∨
      (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.flags.zero = true := by
  have boundary := fullCompile_cons_heap_boundary_word compiled data ds
  by_cases less : (before.bus.machine.arch.regs .cx).toNat < 65528
  · left
    rw [(fullImageCons_heap_cmp_returned_frame profiles cursor before).1,fullImageCons_heap_cmp_arch]
    apply (nativeCons_heapCmp_carry before.bus.machine.arch).2
    change (before.bus.machine.arch.regs .cx).toNat < (fullImageConsHeapBoundaryWord before.bus.machine.arch).toNat
    rw [boundary];simpa using less
  · right
    have value : (before.bus.machine.arch.regs .cx).toNat = 65528 := by omega
    have same : before.bus.machine.arch.regs .cx = BitVec.ofNat 16 65528 := BitVec.eq_of_toNat_eq (by simpa using value)
    rw [(fullImageCons_heap_cmp_returned_frame profiles cursor before).1,fullImageCons_heap_cmp_arch]
    change (SectorLisp.X86.aluFlags .cmp (before.bus.machine.arch.regs .cx)
      (fullImageConsHeapBoundaryWord before.bus.machine.arch) before.bus.machine.arch.flags).zero = true
    rw [boundary,same];simp [SectorLisp.X86.aluFlags,SectorLisp.X86.aluResult]

end SlispCompiler.Correctness
