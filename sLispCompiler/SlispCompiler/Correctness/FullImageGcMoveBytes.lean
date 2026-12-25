import SlispCompiler.Correctness.FullImageGcCallRoot
import SectorLisp.X86.GcMoveSetup
import SectorLisp.X86.GcCollection

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual REP writes are confined to its bounded destination interval. CS is
independent of the data-copy segments. -/
theorem fullImageGcRep_interval_frame {st : State}
    (forward : st.flags.direction=false)
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536)
    {p : Address}
    (outside : p.toNat<31744+(st.regs .di).toNat ∨
      31744+(st.regs .di).toNat+(st.regs .cx).toNat ≤ p.toNat) :
    (repMovsbData st).memory p=st.memory p := by
  apply repMovsbData_frame st forward ds es sourceBound destinationBound
  intro i inside equal
  have number := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,physical_boot_toNat] at number
  rcases outside with low | high <;> omega

private theorem fullImageGcRep_executable_byte {image : Image} {st : State}
    (executionSegment : image.executionSegment=0x2000)
    (forward : st.flags.direction=false)
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536)
    {offset : Nat} (bounded : offset<65536) :
    (execute .repMovsb 2 st).memory
      (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset))=
    st.memory (physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 offset)) := by
  have point : (physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 offset)).toNat=131072+offset := by
    rw [executionSegment,physical_ofNat_no_wrap (segment := 0x2000)
      (offset := offset) (by decide) bounded (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 131072+offset<1048576)]
  rw [execute_repMovsb]
  exact fullImageGcRep_interval_frame forward ds es sourceBound destinationBound
    (Or.inr (by rw [point]; omega))

/-- REP preserves every actual patched-runtime byte in the relocated CS. -/
theorem RuntimePatchesLoaded.fullImage_gc_rep {text : String} {image : Image}
    {st : State} (compiled : Full.compile text=.ok image)
    (loaded : RuntimePatchesLoaded image st)
    (forward : st.flags.direction=false)
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536) :
    RuntimePatchesLoaded image (execute .repMovsb 2 st) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro offset byte member
  rw [fullImageGcRep_executable_byte addresses.executionSegment forward ds es
    sourceBound destinationBound (addresses.runtimeOffsets offset byte member)]
  exact loaded offset byte member

/-- The entire emitted native code survives the same bounded data move. -/
theorem CodeBytesLoaded.fullImage_gc_rep {text : String} {image : Image}
    {st : State} (compiled : Full.compile text=.ok image)
    (loaded : CodeBytesLoaded image st)
    (forward : st.flags.direction=false)
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536)
    (destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536) :
    CodeBytesLoaded image (execute .repMovsb 2 st) := by
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro offset byte member
  rw [fullImageGcRep_executable_byte addresses.executionSegment forward ds es
    sourceBound destinationBound (codeOffset_lt addresses.codeBound member)]
  exact loaded offset byte member

/-- Initial static heap bytes and compiler boundary words survive compaction
when the saved mark lies beyond the initial image and the scratch bound holds. -/
theorem DataBytesLoaded.fullImage_gc_rep {text : String} {image : Image}
    {st : State} {mark base count : Nat}
    (compiled : Full.compile text=.ok image) (loaded : DataBytesLoaded image st)
    (forward : st.flags.direction=false)
    (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (order : mark ≤ base) (capacity : base+count<8192)
    (si : st.regs .si=encodeCell base) (di : st.regs .di=encodeCell mark)
    (cx : st.regs .cx=BitVec.ofNat 16 (4*count))
    (initialBound : image.initialHeap.size ≤ mark) :
    DataBytesLoaded image (execute .repMovsb 2 st) := by
  have siNat : (st.regs .si).toNat=32768+4*base := by
    rw [si,encodeCell_toNat (by omega)]
  have diNat : (st.regs .di).toNat=32768+4*mark := by
    rw [di,encodeCell_toNat (by omega)]
  have cxNat : (st.regs .cx).toNat=4*count := by
    rw [cx]; simp only [BitVec.toNat_ofNat]; omega
  have sourceBound : (st.regs .si).toNat+(st.regs .cx).toNat<65536 := by
    rw [siNat,cxNat]; omega
  have destinationBound : (st.regs .di).toNat+(st.regs .cx).toNat<65536 := by
    rw [diNat,cxNat]; omega
  have addresses := (fullCompile_loaderCertificate compiled).addresses
  intro offset byte member
  have bounded := addresses.dataOffsets offset byte member
  have range := fullCompile_dataHeapRange compiled offset byte member
  have point : (physical (BitVec.ofNat 16 image.layout.segment)
      (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [addresses.dataSegment,physical_ofNat_no_wrap (segment := 0x7c0)
      (offset := offset) (by decide) bounded (by omega)]
    simp [Nat.mod_eq_of_lt (by omega : 31744+offset<1048576)]
  rw [execute_repMovsb]
  apply Eq.trans (fullImageGcRep_interval_frame forward ds es sourceBound destinationBound ?_)
    (loaded offset byte member)
  rw [point,diNat,cxNat]
  rcases range with low | high
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

#print axioms SlispCompiler.Correctness.fullImageGcRep_interval_frame
#print axioms SlispCompiler.Correctness.RuntimePatchesLoaded.fullImage_gc_rep
#print axioms SlispCompiler.Correctness.CodeBytesLoaded.fullImage_gc_rep
#print axioms SlispCompiler.Correctness.DataBytesLoaded.fullImage_gc_rep
end SlispCompiler.Correctness
