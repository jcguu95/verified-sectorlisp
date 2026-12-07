import SectorLisp.X86.GetListReaderPrefixReturn
import SectorLisp.X86.GetListNilReturn
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual shared371 XOR/RET derives the NIL word, full general reader
post and unchanged spare interval. The auxiliary flag is an execution choice;
no final NIL register, RAM frame or returned machine state is assumed. -/
theorem get_list_nil_reader_spare_return {reader : AssemblyReader.ReaderState} {st : State}
    {world : BiosWorld} {limit : Nat}
    (rep : AssemblyReaderRep reader st world) (spare : ReaderSpareBytes st reader.finish limit)
    (code : RuntimeCodeLoaded st) (entry : st.ip=371) (auxiliary : Bool) :
    ArchitectureCore.Steps 2 st (getListNilReturn auxiliary st) ∧
      BiosExecution 2 st (getListNilReturn auxiliary st) world world [] ∧
      ReaderProcedurePost reader reader st (getListNilReturn auxiliary st) world (.atom 0) ∧
      ReaderSpareBytes (getListNilReturn auxiliary st) reader.finish limit := by
  have actual := get_list_nil_return_execution rep.evaluation code entry world auxiliary
  have frame := actual.2.2.frame
  have symbols : SymbolScanRep (getListNilReturn auxiliary st) 0 reader.records reader.finish := by
    apply symbol_scan_frame rep.symbols
    intro offset inside
    rw [frame.memory,frame.segments]
  have pending : readByteReg (getListNilReturn auxiliary st) .dl=reader.pending := by
    have dx := frame.registers .dx (by decide) (by decide)
    simpa only [readByteReg,byteRegWord,byteRegHigh,dx] using rep.pending
  have represented : AssemblyReaderRep reader (getListNilReturn auxiliary st) world :=
    ⟨actual.2.2.representation,symbols,pending,rep.environment⟩
  have caller : ∀ offset : Word, (st.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListNilReturn auxiliary st) .ss offset=loadWord st .ss offset := by
    intro offset above below
    simp only [loadWord,frame.memory,frame.segments]
  have common : ReaderProcedurePost reader reader st (getListNilReturn auxiliary st) world (.atom 0) :=
    ⟨represented,actual.2.2.code,actual.2.2.result,by change (0 : Nat)<32768; decide,
      frame.returned,frame.stack,frame.segments,frame.direction,frame.interrupt,frame.trap,caller,
      frame.registers .bx (by decide) (by decide)⟩
  have preserved : ReaderSpareBytes (getListNilReturn auxiliary st) reader.finish limit := by
    refine ⟨spare.ordered,spare.bounded,?_⟩
    intro offset above below
    rw [frame.memory,frame.segments]
    exact spare.bytes offset above below
  exact ⟨actual.1,actual.2.1,common,preserved⟩

/-- Complete NIL ListStack leaf from whole resources and original spare RAM.
The real288 CALL/scanner/closing dispatch and shared XOR/RET are constructed
as one execution, with exact scanner events, original caller post and unchanged
spare region. There is no recursive machine result or post-scan zero input. -/
theorem get_list_nil_whole_resource_execution {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output (.atom 0) events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) :
    ∃ (count : Nat) (out : State) (after : BiosWorld), ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after events ∧ ReaderProcedurePost reader output before out after (.atom 0) ∧
      ReaderSpareBytes out output.finish limit := by
  obtain ⟨result,observed,closing,outputSame,eventSame⟩ :=
    AssemblyReader.read_list_nil_exact (AssemblyReader.list_stack_semantics certificate)
  obtain ⟨count,middle,after,steps,bios,pre,classification,destination,nonempty,preserved,continuation,sourceRoom⟩ :=
    get_list_reader_spare_budget_prefix certificate whole.resources spare whole.names.limitFloor observed
      supply assumptions rep code entry forward cs es ss zero
  have closingByte : result.token=[(41 : Byte)] := closing
  have nilEntry : middle.ip=371 := by simpa only [if_pos closingByte] using pre.entry
  have nil := get_list_nil_reader_spare_return pre.representation preserved pre.code nilEntry false
  have machine : BiosExecution (count+2) before (getListNilReturn false middle) world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
    simpa only [List.append_nil] using bios_execution_append bios nil.2.1
  have common := get_list_reader_prefix_return_transport pre nil.2.2.1 whole.resources.stackUpper
  have spareOut := nil.2.2.2
  rw [←eventSame] at machine
  rw [←outputSame] at common spareOut
  exact ⟨count+2,getListNilReturn false middle,after,bios_execution_steps machine,machine,common,spareOut⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_nil_reader_spare_return
#print axioms SectorLisp.X86.get_list_nil_whole_resource_execution
