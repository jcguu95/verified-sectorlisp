import SectorLisp.X86.GetListObjectEntryResources
import SectorLisp.X86.AssemblyReaderRep

namespace SectorLisp.X86

/-- CALL295 preserves the complete reader state, including the already
scanned token, lookahead and external world. This is the entry185 continuation;
it does not scan a second token or assume a head result. -/
theorem get_list_object_reader_entry {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {scratch : Nat} {token : List Byte}
    (rep : AssemblyReaderRep reader before world) (tokenRep : ScratchTokenRep before scratch token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295) (high : 32768≤scratch)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-2)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-2) :
    GetListObjectEntryPost reader.eval before (getListObjectCall before) scratch token reader.records reader.finish world ∧
      AssemblyReaderRep reader (getListObjectCall before) world := by
  have actual := get_list_object_entry_resources rep.evaluation tokenRep rep.symbols code entry high
    cs ss lower upper fields tableSeparate world
  have pending : readByteReg (getListObjectCall before) .dl=reader.pending := by
    have dx := actual.registers .dx (by decide)
    simpa only [readByteReg,byteRegWord,byteRegHigh,dx] using rep.pending
  exact ⟨actual,⟨actual.representation,actual.symbols,pending,rep.environment⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_object_reader_entry
