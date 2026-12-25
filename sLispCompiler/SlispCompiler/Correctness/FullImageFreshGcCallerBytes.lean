import SlispCompiler.Correctness.FullImageFreshGcParentFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Both fresh-prefix stores occupy [parentSP-4,parentSP). -/
theorem FullImageGcFreshPrefixFrame.stack_frame
    {before child : State} (frame : FullImageGcFreshPrefixFrame before child)
    (ss : before.segments .ss = 0x7c0)
    (lower : 4 ≤ (before.regs .sp).toNat)
    {p : Address}
    (outside : p.toNat < 31744+((before.regs .sp).toNat-4) ∨
      31744+(before.regs .sp).toNat ≤ p.toNat) :
    child.memory p = before.memory p := by
  obtain ⟨first,second,memory⟩ := frame.stores
  have d2 := word_decrement_toNat (before.regs .sp) 2 (by omega)
  have d4 := word_decrement_toNat (before.regs .sp) 4 lower
  have a2 : (physical (before.segments .ss) (before.regs .sp-2)).toNat =
      31744+((before.regs .sp).toNat-2) := by
    rw [ss,physical_boot_toNat]; exact congrArg (31744+·) d2
  have a4 : (physical (before.segments .ss) (before.regs .sp-4)).toNat =
      31744+((before.regs .sp).toNat-4) := by
    rw [ss,physical_boot_toNat]; exact congrArg (31744+·) d4
  rw [memory]
  rw [write16_interval_frame
    (lower := 31744+((before.regs .sp).toNat-4))
    (upper := 31744+(before.regs .sp).toNat)
    (by rw [a4]; have := (before.regs .sp).isLt; omega)
    (by rw [a4]; omega) (by rw [a4]; omega) outside]
  rw [write16_interval_frame
    (lower := 31744+((before.regs .sp).toNat-4))
    (upper := 31744+(before.regs .sp).toNat)
    (by rw [a2]; have := (before.regs .sp).isLt; omega)
    (by rw [a2]; omega) (by rw [a2]; omega) outside]

/-- The cdr continuation's exact stack frame needs only SS and numeric bounds,
so it applies to the compiled image's relocated CS. -/
theorem fullImageGcCdr_stack_frame {st : State} (entry : st.ip=315)
    (ss : st.segments .ss=0x7c0) (lower : 2 ≤ (st.regs .sp).toNat)
    {p : Address}
    (outside : p.toNat < 31744+((st.regs .sp).toNat-2) ∨
      31744+(st.regs .sp).toNat+2 ≤ p.toNat) :
    (gcCdr3 st).memory p=st.memory p := by
  have dec : (st.regs .sp-2).toNat=(st.regs .sp).toNat-2 :=
    word_decrement_toNat (st.regs .sp) 2 lower
  have first : (physical (st.segments .ss) (st.regs .sp)).toNat=
      31744+(st.regs .sp).toNat := by rw [ss,physical_boot_toNat]
  have second : (physical (st.segments .ss) (st.regs .sp-2)).toNat=
      31744+((st.regs .sp).toNat-2) := by rw [ss,physical_boot_toNat,dec]
  have secondExact : (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2)).toNat=
      31744+((st.regs .sp).toNat-2) := second
  rw [gc_cdr_memory st entry]
  rw [write16_interval_frame
    (lower := 31744+((st.regs .sp).toNat-2))
    (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [secondExact]; have := (st.regs .sp).isLt; omega)
    (by rw [secondExact]; omega) (by rw [secondExact]; omega) outside]
  rw [write16_interval_frame
    (lower := 31744+((st.regs .sp).toNat-2))
    (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [first]; have := (st.regs .sp).isLt; omega)
    (by rw [first]; omega) (by rw [first]; omega) outside]

/-- Native Cons guards preserve the canonical finish memory actions. -/
theorem fullImageGcFinishAdjusted_memory (st : State) (target : Nat) :
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip st target))).memory =
      (gcFinish11 st).memory := by
  change (cons3 (fullImageGcFinishConsAfterHeapSkip st target)).memory =
    (cons3 (gcFinish2 st)).memory
  simp only [cons3_memory,fullImageGcFinishConsFrame_memory,
    consFirst,consSecond,fullImageGcFinishConsFrame_segments,
    fullImageGcFinishConsFrame_registers]

/-- The exact four-byte scratch allocation frame does not constrain CS. -/
theorem fullImageGcCons_interval_frame {st : State}
    (ds : st.segments .ds=0x7c0) (bx : st.regs .bx=2)
    (upper : (st.regs .cx).toNat+4<65536) {p : Address}
    (outside : p.toNat < 31744+(st.regs .cx).toNat ∨
      31744+(st.regs .cx).toNat+4 ≤ p.toNat) :
    (cons6 st).memory p=st.memory p := by
  have first : (consFirst st).toNat=31744+(st.regs .cx).toNat := by
    rw [consFirst,ds,physical_boot_toNat]
  have second : (consSecond st).toNat=31744+(st.regs .cx).toNat+2 := by
    rw [consSecond,ds,physical_boot_toNat,bx]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have f := word_interval_apart
    (show (consFirst st).toNat+1<1048576 by rw [first]; omega)
    (show 31744+(st.regs .cx).toNat ≤ (consFirst st).toNat by rw [first]; omega)
    (show (consFirst st).toNat+2 ≤ 31744+(st.regs .cx).toNat+4 by rw [first]; omega)
    outside
  have s := word_interval_apart
    (show (consSecond st).toNat+1<1048576 by rw [second]; omega)
    (show 31744+(st.regs .cx).toNat ≤ (consSecond st).toNat by rw [second]; omega)
    (show (consSecond st).toNat+2 ≤ 31744+(st.regs .cx).toNat+4 by rw [second]; omega)
    outside
  exact cons_frame f.1 f.2 s.1 s.2

/-- The actual finish writes one stack word and one scratch cell; native
routing and both returns add no memory action. -/
theorem fullImageGcFinishAdjusted_interval_frame {st : State} {target : Nat}
    (entry : st.ip=320) (ss : st.segments .ss=0x7c0)
    (ds : st.segments .ds=0x7c0) (bx : st.regs .bx=2)
    (heapUpper : (st.regs .cx).toNat+4<65536) {p : Address}
    (stackOutside : p.toNat < 31744+(st.regs .sp).toNat ∨
      31744+(st.regs .sp).toNat+2 ≤ p.toNat)
    (heapOutside : p.toNat < 31744+(st.regs .cx).toNat ∨
      31744+(st.regs .cx).toNat+4 ≤ p.toNat) :
    (gcAdjust3 (cons6 (fullImageGcFinishConsAfterHeapSkip st target))).memory p =
      st.memory p := by
  rw [fullImageGcFinishAdjusted_memory]
  change (cons6 (gcFinish2 st)).memory p=st.memory p
  have ds' : (gcFinish2 st).segments .ds=0x7c0 := ds
  have bx' : (gcFinish2 st).regs .bx=2 := by rw [gc_finish_entry_regs]; exact bx
  have cx' : (gcFinish2 st).regs .cx=st.regs .cx := by simp [gc_finish_entry_regs]
  rw [fullImageGcCons_interval_frame ds' bx' (by rw [cx']; exact heapUpper)
    (by simpa only [cx'] using heapOutside),gc_finish_call_memory st entry]
  have address : (physical (st.segments .ss) (st.regs .sp)).toNat=
    31744+(st.regs .sp).toNat := by rw [ss,physical_boot_toNat]
  exact write16_interval_frame
    (lower := 31744+(st.regs .sp).toNat)
    (upper := 31744+(st.regs .sp).toNat+2)
    (by rw [address]; have := (st.regs .sp).isLt; omega)
    (by rw [address]; omega) (by rw [address]; omega) stackOutside

#print axioms SlispCompiler.Correctness.FullImageGcFreshPrefixFrame.stack_frame
#print axioms SlispCompiler.Correctness.fullImageGcCdr_stack_frame
#print axioms SlispCompiler.Correctness.fullImageGcFinishAdjusted_memory
#print axioms SlispCompiler.Correctness.fullImageGcCons_interval_frame
#print axioms SlispCompiler.Correctness.fullImageGcFinishAdjusted_interval_frame
end SlispCompiler.Correctness
