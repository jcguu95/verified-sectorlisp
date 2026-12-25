import SectorLisp.X86.GetListCons
import SectorLisp.X86.ConsSymbolScan
import SectorLisp.X86.AssemblyReaderRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- The actual JMP/POP preserve the lower symbol bytes, and Cons writes only
its derived upper heap interval. Thus the recursive tail's updated ordered
symbol table survives the final physical cons allocation. -/
theorem get_list_cons_symbol_scan {semantic : AssemblyLisp.EvalState} {st : State}
    {start finish : Nat} {records : List (Nat × List Byte)}
    (rep : EvalMemoryRep semantic st) (scan : SymbolScanRep st start records finish)
    (room : semantic.data.next+1<8192) (bx : st.regs .bx=2)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3<32768) :
    SymbolScanRep (getListCons st) start records finish := by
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
    have bounded := (st.regs .sp).isLt
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  have layout := machineHeap_cons_layout popRep.heap room cs ss bx
    (by rw [stackNat]; omega) (by rw [stackNat]; omega)
  have popScan : SymbolScanRep (evlisConsPop (getListJoin st)) start records finish := by
    apply symbol_scan_frame scan
    intro offset inside
    simp only [evlisConsPop,execute,setReg,setIp,getListJoin]
  exact cons_symbol_scan popScan layout

/-- Final nonempty-list allocation refines the pure reader allocState,
retaining the recursive tail's names, lookahead/cache and external world.
The actual saved head and tail result words supply the exact new cell fields. -/
theorem get_list_cons_reader_rep {reader : AssemblyReader.ReaderState} {st : State}
    {world : BiosWorld} {head tail : Ptr}
    (rep : AssemblyReaderRep reader st world)
    (savedHead : loadWord st .ss (st.regs .sp)=encodePtr head) (tailWord : st.regs .ax=encodePtr tail)
    (headBound : PtrInHeap reader.eval.data.next head) (tailBound : PtrInHeap reader.eval.data.next tail)
    (code : RuntimeCodeLoaded st) (entry : st.ip=302) (room : reader.eval.data.next+1<8192)
    (bx : st.regs .bx=2) (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0)
    (lower : 512≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+3<32768) :
    ArchitectureCore.Steps 8 st (getListCons st) ∧
      BiosExecution 8 st (getListCons st) world world [] ∧
      AssemblyReaderRep (AssemblyReader.allocState reader head tail) (getListCons st) world ∧
      (getListCons st).regs .ax=encodePtr (.cell reader.eval.data.next) ∧
      GetListConsPost reader.eval st (getListCons st) head tail := by
  have actual := get_list_cons_execution rep.evaluation savedHead tailWord headBound tailBound
    code entry room bx cs ss lower upper world
  have post := actual.2.2.1
  have symbols := get_list_cons_symbol_scan rep.evaluation rep.symbols room bx cs ss lower upper
  have pending : readByteReg (getListCons st) .dl=reader.pending := by
    simpa only [readByteReg,byteRegWord,byteRegHigh,post.environment] using rep.pending
  have represented : AssemblyReaderRep (AssemblyReader.allocState reader head tail) (getListCons st) world :=
    ⟨post.representation,symbols,pending,rep.environment⟩
  exact ⟨actual.1,actual.2.1,represented,post.resultWord,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_cons_symbol_scan
#print axioms SectorLisp.X86.get_list_cons_reader_rep
