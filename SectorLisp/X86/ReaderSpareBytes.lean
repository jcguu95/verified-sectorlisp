import SectorLisp.X86.GetObjectAtomResourceBase
import SectorLisp.X86.GetListConsReaderRep
import SectorLisp.X86.InternCopyBytes

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Original spare-name RAM is an inclusive interval through a chosen final
frontier. Every byte is zero initially. This is an explicit RAM condition,
not a claim that unused memory is automatically zero or that READ succeeds. -/
structure ReaderSpareBytes (st : State) (frontier limit : Nat) : Prop where
  ordered : frontier≤limit
  bounded : limit<32768
  bytes : ∀ offset : Nat, frontier≤offset → offset≤limit →
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=0

/-- Advancing a semantic table frontier restricts the same original spare
interval. Later machine proofs must separately establish preservation. -/
theorem reader_spare_bytes_restrict {st : State} {frontier next limit : Nat}
    (spare : ReaderSpareBytes st frontier limit) (monotone : frontier≤next) (within : next≤limit) :
    ReaderSpareBytes st next limit :=
  ⟨within,spare.bounded,fun offset above below => spare.bytes offset (Nat.le_trans monotone above) below⟩

/-- Spare interval RAM supplies the particular next-empty byte required for
this missing name. Code/atomic separation remains independently explicit. -/
theorem reader_append_memory_of_spare {reader : AssemblyReader.ReaderState}
    {st : State} {token : List Byte} {limit : Nat}
    (spare : ReaderSpareBytes st reader.finish limit)
    (within : reader.finish+token.length+1≤limit) (codeSeparate : 471≤reader.finish)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<reader.finish) :
    ReaderAppendMemory reader st token :=
  ⟨codeSeparate,fields,spare.bytes _ (by omega) within⟩

/-- Actual REP MOVSB219 preserves the entire remaining spare suffix, not
only the next-empty byte. Its exact write interval ends at the new frontier.
Subsequent procedure return and recursive caller frames remain separate. -/
theorem intern_copy_spare_bytes {st : State} {scratch finish limit : Nat} {token : List Byte}
    (spare : ReaderSpareBytes st finish limit) (within : finish+token.length+1≤limit)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 finish)
    (count : st.regs .cx=BitVec.ofNat 16 (token.length+1))
    (forward : st.flags.direction=false) (ds : st.segments .ds=0x7c0) (es : st.segments .es=0x7c0)
    (sourceEnd : scratch+token.length+1<65536) :
    ReaderSpareBytes (internCopy st) (finish+token.length+1) limit := by
  have destinationEnd : finish+token.length+1<32768 := by have bound := spare.bounded; omega
  have segments : (internCopy st).segments=st.segments := by
    rw [internCopy,execute_repMovsb]
    exact repMovsbData_segments st
  refine ⟨within,spare.bounded,?_⟩
  intro offset above below
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bound := spare.bounded
    omega
  rw [segments]
  have frame := intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd
    (point := physical (st.segments .ds) (BitVec.ofNat 16 offset)) (Or.inr (by rw [point]; omega))
  exact frame.trans (spare.bytes offset (by omega) below)

/-- All lower-half spare bytes survive the exact four-byte Cons heap stores.
Cons allocates above32768; the reserved name interval stays below32768. -/
theorem cons_spare_bytes {st : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes st frontier limit) (layout : ConsLayout st) :
    ReaderSpareBytes (cons6 st) frontier limit := by
  refine ⟨spare.ordered,spare.bounded,?_⟩
  intro offset above below
  change (cons6 st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=0
  have frame := cons_interval_frame layout (p := physical (st.segments .ds) (BitVec.ofNat 16 offset))
    (Or.inl (by
      rw [layout.ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bound := spare.bounded
      have heapLower := layout.heapLower
      omega))
  exact frame.trans (spare.bytes offset above below)

/-- The actual302 JMP/POP and shared Cons preserve spare-name RAM through
final list allocation. This is the same concrete getListCons used by the
reader execution proof, with its layout derived from represented heap/SP. -/
theorem get_list_cons_spare_bytes {semantic : AssemblyLisp.EvalState} {st : State}
    {frontier limit : Nat} (spare : ReaderSpareBytes st frontier limit)
    (rep : EvalMemoryRep semantic st) (room : semantic.data.next+1<8192) (bx : st.regs .bx=2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3<32768) :
    ReaderSpareBytes (getListCons st) frontier limit := by
  have joinedRep : EvalMemoryRep semantic (getListJoin st) := by
    constructor
    · refine ⟨rep.heap.ds,rep.heap.capacity,rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
      intro address car cdr found
      simpa only [MachineCell,loadWord,getListJoin,setIp] using rep.heap.encoded address car cdr found
    · simpa only [AtomicFieldsRep,MachineCell,loadWord,getListJoin,setIp] using rep.atomic
    · exact rep.cache
  have popRep := evlis_cons_pop_rep joinedRep
  have stackNat : ((evlisConsPop (getListJoin st)).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    change (st.regs .sp+2).toNat=(st.regs .sp).toNat+2
    have bound := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  have layout := machineHeap_cons_layout popRep.heap room cs ss bx
    (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  have popSpare : ReaderSpareBytes (evlisConsPop (getListJoin st)) frontier limit := by
    refine ⟨spare.ordered,spare.bounded,?_⟩
    simpa only [evlisConsPop,execute,setReg,setIp,getListJoin] using spare.bytes
  exact cons_spare_bytes popSpare layout

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_spare_bytes_restrict
#print axioms SectorLisp.X86.reader_append_memory_of_spare
#print axioms SectorLisp.X86.intern_copy_spare_bytes
#print axioms SectorLisp.X86.cons_spare_bytes
#print axioms SectorLisp.X86.get_list_cons_spare_bytes
