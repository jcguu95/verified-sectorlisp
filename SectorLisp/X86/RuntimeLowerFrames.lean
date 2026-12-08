import SectorLisp.X86.RuntimeSpareRep

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- A concrete byte frame for the complete lower interval through the
common reader limit. It protects both existing names and the zero suffix. -/
structure RuntimeLowerFrame (before out : State) (limit : Nat) : Prop where
  segments : out.segments=before.segments
  bytes : ∀ offset : Nat, offset≤limit →
    out.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset))=
      before.memory (physical (before.segments .ds) (BitVec.ofNat 16 offset))

theorem runtime_lower_frame_readonly {before out : State} {limit : Nat}
    (memory : out.memory=before.memory) (segments : out.segments=before.segments) :
    RuntimeLowerFrame before out limit := by
  refine ⟨segments,?_⟩
  intro offset bounded
  rw [memory]

theorem runtime_lower_frame_trans {before middle out : State} {limit : Nat}
    (first : RuntimeLowerFrame before middle limit) (second : RuntimeLowerFrame middle out limit) :
    RuntimeLowerFrame before out limit := by
  refine ⟨second.segments.trans first.segments,?_⟩
  intro offset bounded
  have after := second.bytes offset bounded
  rw [first.segments] at after
  exact after.trans (first.bytes offset bounded)

/-- A derived lower byte frame and evaluator memory post preserve the
complete runtime representation when semantic names/frontier stay unchanged.
No output representation or spare RAM condition is assumed. -/
theorem runtime_lower_frame_rep {input output : RuntimeEvalState} {before out : State} {limit : Nat}
    (rep : RuntimeSpareRep input before limit) (evaluation : EvalMemoryRep output.eval out)
    (records : output.records=input.records) (finish : output.finish=input.finish)
    (frame : RuntimeLowerFrame before out limit) : RuntimeSpareRep output out limit := by
  have scan : SymbolScanRep out 0 output.records output.finish := by
    rw [records,finish]
    apply symbol_scan_frame rep.runtime.symbols
    intro offset inside
    have preservedByte := frame.bytes offset (Nat.le_trans inside rep.spare.ordered)
    simpa only [frame.segments] using preservedByte
  have spare : ReaderSpareBytes out output.finish limit := by
    rw [finish]
    apply reader_spare_byte_frame rep.spare frame.segments
    intro offset above below
    exact frame.bytes offset below
  exact ⟨⟨evaluation,scan⟩,spare⟩

theorem cons_runtime_lower_frame {before : State} {limit : Nat}
    (layout : ConsLayout before) (bounded : limit<32768) : RuntimeLowerFrame before (cons6 before) limit := by
  refine ⟨rfl,?_⟩
  intro offset inside
  apply cons_interval_frame layout
  apply Or.inl
  rw [layout.ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  have heapLower := layout.heapLower
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_lower_frame_readonly
#print axioms SectorLisp.X86.runtime_lower_frame_trans
#print axioms SectorLisp.X86.runtime_lower_frame_rep
#print axioms SectorLisp.X86.cons_runtime_lower_frame
