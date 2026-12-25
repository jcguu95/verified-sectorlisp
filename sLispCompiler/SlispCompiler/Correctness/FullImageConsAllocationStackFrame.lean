import SlispCompiler.Correctness.FullImageFreshGcFinalBytes

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Every caller word below the heap is preserved by both actual pair stores. -/
theorem fullImageCons_allocation_stack_word {st : State} {next : Nat}
    (ds : st.segments .ds = 0x7c0) (ss : st.segments .ss = 0x7c0)
    (bx : st.regs .bx = 2) (cx : st.regs .cx = encodeCell next) (room : next+1 < 8192)
    (caller : Word) (below : caller.toNat+1 < 32768) :
    loadWord (cons3 st) .ss caller = loadWord st .ss caller := by
  have frontier : (st.regs .cx).toNat = 32768+4*next := by rw [cx,encodeCell_toNat (by omega)]
  have second : (st.regs .bx+st.regs .cx).toNat = 32770+4*next := by
    rw [bx,BitVec.toNat_add,frontier];change (2+(32768+4*next))%65536 = 32770+4*next
    rw [Nat.mod_eq_of_lt (by omega)];omega
  have firstNat : (consFirst st).toNat = 31744+32768+4*next := by rw [consFirst,ds,physical_boot_toNat,frontier];omega
  have secondNat : (consSecond st).toNat = 31744+32770+4*next := by rw [consSecond,ds,physical_boot_toNat,second];omega
  have callerNat : (physical (st.segments .ss) caller).toNat = 31744+caller.toNat := by rw [ss,physical_boot_toNat]
  have firstApart : WordApart (physical (st.segments .ss) caller) (consFirst st) :=
    wordApart_of_lt (by rw [callerNat];omega) (by rw [firstNat];omega) (by rw [callerNat,firstNat];omega)
  have secondApart : WordApart (physical (st.segments .ss) caller) (consSecond st) :=
    wordApart_of_lt (by rw [callerNat];omega) (by rw [secondNat];omega) (by rw [callerNat,secondNat];omega)
  unfold loadWord
  rw [show (cons3 st).segments .ss = st.segments .ss by rfl,cons3_memory,
    read16_frame secondApart.1 secondApart.2.1 secondApart.2.2.1 secondApart.2.2.2,
    read16_frame firstApart.1 firstApart.2.1 firstApart.2.2.1 firstApart.2.2.2]

end SlispCompiler.Correctness
