import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.HeapRep

namespace SectorLisp.X86.FirmwareAdmittedConsStoreFrameDraft

open ContextualFirmwareDesignDraft FirmwareCpuWriteFrameDraft

/- SOURCE ONLY: the two stores change real heap RAM inside the boot segment.
No whole-memory equality, supplied output frame or successful trace is assumed. -/
theorem cons_first_store_outside {st : State} (layout : ConsLayout st) :
    OutsideInterpreterWriteFrame (cons1 st) (cons2 st) := by
  intro point outside
  rw [cons2_memory]
  change write16 st.memory (physical (st.segments .ds) (st.regs .cx))
    (st.regs .di) point = st.memory point
  rw [layout.ds]
  exact boot_word_frame st.memory (st.regs .cx) (st.regs .di)
    (by have upper := layout.heapUpper; omega) point outside

/-- The second word is written to the actual memory left by the first word. -/
theorem cons_second_store_outside {st : State} (layout : ConsLayout st) :
    OutsideInterpreterWriteFrame (cons2 st) (cons3 st) := by
  have secondNat : (st.regs .bx+st.regs .cx).toNat = (st.regs .cx).toNat+2 := by
    rw [layout.bx]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have upper := layout.heapUpper
    omega
  have noWrap : (st.regs .bx+st.regs .cx).toNat+1 < 65536 := by
    rw [secondNat]
    have upper := layout.heapUpper
    omega
  intro point outside
  rw [cons3_memory,cons2_memory]
  unfold consFirst consSecond
  rw [layout.ds]
  exact boot_word_frame
    (write16 st.memory (physical 0x7c0 (st.regs .cx)) (st.regs .di))
    (st.regs .bx+st.regs .cx) (st.regs .ax) noWrap point outside

/-- Original represented current heap and one-cell capacity derive both
actual store frames. These are the existing Cons layout premises, not an
additional allocation limit or per-step machine-success hypothesis. -/
theorem cons_original_heap_two_stores_outside {st : State} {heap : Heap} {next : Nat}
    (representation : MachineHeap st heap next) (capacity : next+1 < 8192)
    (cs : st.segments .cs = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (bx : st.regs .bx = 2) (lower : 512 ≤ (st.regs .sp).toNat)
    (upper : (st.regs .sp).toNat+1 < 32768) :
    OutsideInterpreterWriteFrame (cons1 st) (cons2 st) ∧
    OutsideInterpreterWriteFrame (cons2 st) (cons3 st) := by
  have layout := machineHeap_cons_layout representation capacity cs ss bx lower upper
  exact ⟨cons_first_store_outside layout,cons_second_store_outside layout⟩

end SectorLisp.X86.FirmwareAdmittedConsStoreFrameDraft

#print axioms SectorLisp.X86.FirmwareAdmittedConsStoreFrameDraft.cons_first_store_outside
#print axioms SectorLisp.X86.FirmwareAdmittedConsStoreFrameDraft.cons_second_store_outside
#print axioms SectorLisp.X86.FirmwareAdmittedConsStoreFrameDraft.cons_original_heap_two_stores_outside
