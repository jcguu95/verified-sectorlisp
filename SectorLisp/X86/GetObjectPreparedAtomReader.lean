import SectorLisp.X86.InternReaderReturn
import SectorLisp.X86.GetObjectFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Atomic GetObject185 continuation, without fabricating a scanner witness or
rescanning input. The caller's already-proved token/AL classification and DI
extent select the actual CMP/JE path. Full Intern correctness then constructs
the computed reader atom and original caller return with no BIOS events.
The final mutual reader theorem must derive those entry relations from its
actual preceding scanner. Conditional append conditions describe original RAM. -/
theorem get_object_prepared_atom_reader {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before : State} {world : BiosWorld} {token : List Byte}
    (rep : AssemblyReaderRep reader before world)
    (tokenRep : ScratchTokenRep before (32768+4*reader.eval.data.next) token)
    (destination : (before.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (notOpening : token≠[40]) (nonempty : token≠[])
    (code : RuntimeCodeLoaded before) (entry : before.ip=185)
    (es : before.segments .es=0x7c0) (forward : before.flags.direction=false)
    (zero : readByteReg before .bh=0) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-2)
    (appendResources : firstInitialName token reader.records=none →
      InternAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish token) :
    ∃ (count : Nat) (out : State), ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world world [] ∧
      AssemblyReader.ReadObject context token reader (AssemblyReader.internState reader token)
        (.atom (internName token reader.records reader.finish).symbol) [] ∧
      ReaderProcedurePost reader (AssemblyReader.internState reader token) before out world
        (.atom (internName token reader.records reader.finish).symbol) := by
  have dispatch := get_object_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have notByte : readByteReg before .al ≠ BitVec.ofNat 8 40 := fun actual => notOpening (classification.mp actual)
  have internEntry : (getObjectDispatch before).ip=189 := by
    simpa only [if_neg notByte] using frame.entry
  have start : (before.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [rep.evaluation.heap.frontier,encodeCell_toNat rep.evaluation.heap.capacity]
  have countBound : token.length+1<65536 := by
    have bound := tokenRep.bound
    omega
  have actualStart : ((getObjectDispatch before).regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [frame.registers]
    exact start
  have actualDestination : ((getObjectDispatch before).regs .di).toNat=32768+4*reader.eval.data.next+token.length := by
    rw [frame.registers]
    exact destination
  have actualZero : readByteReg (getObjectDispatch before) .bh=0 := by
    simpa only [readByteReg,frame.registers] using zero
  obtain ⟨count,out,steps,bios,post,allActual⟩ := intern_procedure_execution
    (get_object_dispatch_eval_memory rep.evaluation frame) (get_object_token_rep tokenRep frame)
    (get_object_symbol_scan rep.symbols frame) nonempty actualStart actualDestination countBound dispatch.2.2.1 internEntry
    (by simpa only [frame.segments] using es) (frame.direction.trans forward) actualZero
    (by simpa only [frame.segments] using cs) (by simpa only [frame.segments] using ss)
    (by simpa only [frame.registers] using lower) (by simpa only [frame.registers] using upper)
    (by simpa only [frame.registers] using fields)
    (Or.inr (by rw [frame.registers]; omega)) (by simpa only [frame.registers] using tableSeparate)
    (fun missing => get_object_append_resources (appendResources missing) frame) world
  have originalPost := get_object_intern_post frame post
  have readerPost := intern_reader_post rep start destination countBound originalPost
  have whole : BiosExecution (2+count) before out world world [] := by
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 bios
  exact ⟨2+count,out,bios_execution_steps whole,whole,
    AssemblyReader.ReadObject.atom notOpening nonempty,readerPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_prepared_atom_reader
