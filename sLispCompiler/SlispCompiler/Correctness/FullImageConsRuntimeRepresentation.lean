import SlispCompiler.Correctness.FullImageConsHeapRepresentation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.AssemblyConcrete
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Allocation is confined to the represented fresh four-byte cell. -/
theorem fullImageCons_lower_byte {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (bx : st.regs .bx=2) (capacity : next+1<8192)
    {point : Address} (below : point.toNat < 64512+4*next) :
    (cons6 st).memory point = st.memory point := by
  obtain ⟨first,second⟩ := fullImageCons_field_addresses heap bx capacity
  have a := address_next_toNat (show (consFirst st).toNat+1<1048576 by omega)
  have b := address_next_toNat (show (consSecond st).toNat+1<1048576 by omega)
  apply cons_frame <;> apply address_ne_of_toNat_ne <;> omega

/-- Atomic CAR/CDR reads remain in the lower half of DS. -/
theorem fullImageCons_lower_word {st : State} {h : Heap} {next : Nat}
    (heap : MachineHeap st h next) (bx : st.regs .bx=2) (capacity : next+1<8192)
    {offset : Word} (below : offset.toNat+1<32768) :
    loadWord (cons6 st) .ds offset = loadWord st .ds offset := by
  apply fullImageCons_old_word heap bx capacity
  change (physical (st.segments .ds) offset).toNat+1 < 64512+4*next
  rw [heap.ds,physical_boot_toNat]
  omega

/-- Full evaluator data representation after source allocation, independently
of the code segment used by the actual native event trace. -/
theorem fullImageCons_evalMemory {semantic : AssemblyLisp.EvalState} {st : State}
    (rep : EvalMemoryRep semantic st) (bx : st.regs .bx=2) (capacity : semantic.data.next+1<8192)
    {p q : Ptr} (car : st.regs .di=encodePtr p) (cdr : st.regs .ax=encodePtr q)
    (hp : PtrInHeap semantic.data.next p) (hq : PtrInHeap semantic.data.next q) :
    EvalMemoryRep (AssemblyLisp.alloc semantic p q) (cons6 st) := by
  refine ⟨fullImageCons_machineHeap rep.heap bx capacity car cdr hp hq,?_,?_⟩
  · intro symbol a b defined
    obtain ⟨bound,⟨ha,hb⟩,fields⟩ := rep.atomic symbol a b defined
    refine ⟨bound,⟨ptrInHeap_mono (by change semantic.data.next ≤ semantic.data.next+1;omega) ha,ptrInHeap_mono (by change semantic.data.next ≤ semantic.data.next+1;omega) hb⟩,?_,?_⟩
    · have frame := fullImageCons_lower_word rep.heap bx capacity (offset := encodePtr (.atom symbol)) (by simp only [encodePtr,BitVec.toNat_ofNat];omega)
      exact frame.trans fields.1
    · have offset : (encodePtr (.atom symbol)+2).toNat+1<32768 := by
        simp only [encodePtr,BitVec.toNat_add,BitVec.toNat_ofNat,show (2 : Word).toNat=2 by decide]
        omega
      exact (fullImageCons_lower_word rep.heap bx capacity offset).trans fields.2
  · rw [cons6_regs]
    exact rep.cache

/-- Actual native allocation preserves symbol scan, BP cache and inclusive
zero suffix needed by future READ, while updating the represented source heap. -/
theorem fullImageCons_runtimeSpare {semantic : RuntimeEvalState} {st : State} {limit : Nat}
    (rep : RuntimeSpareRep semantic st limit) (bx : st.regs .bx=2) (capacity : semantic.eval.data.next+1<8192)
    {p q : Ptr} (car : st.regs .di=encodePtr p) (cdr : st.regs .ax=encodePtr q)
    (hp : PtrInHeap semantic.eval.data.next p) (hq : PtrInHeap semantic.eval.data.next q) :
    RuntimeSpareRep (runtimeAlloc semantic p q) (cons6 st) limit := by
  have frame (offset : Nat) (bounded : offset<32768) :
      (cons6 st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset)) := by
    apply fullImageCons_lower_byte rep.runtime.evaluation.heap bx capacity
    rw [rep.runtime.evaluation.heap.ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨⟨fullImageCons_evalMemory rep.runtime.evaluation bx capacity car cdr hp hq,?_⟩,?_⟩
  · apply symbol_scan_frame rep.runtime.symbols
    intro offset bounded
    exact frame offset (by have := rep.runtime.symbols.bounded;omega)
  · refine ⟨rep.spare.ordered,rep.spare.bounded,?_⟩
    intro offset above below
    exact (frame offset (by have := rep.spare.bounded;omega)).trans (rep.spare.bytes offset above below)

end SlispCompiler.Correctness
