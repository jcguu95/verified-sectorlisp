import SectorLisp.AssemblyReaderNameSpace
import SectorLisp.X86.GetObjectAtomSpareExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Non-opening ObjectStack resource leaf in the same form needed by the
mutual proof. Its computed output/value/events come from semantic inversion;
whole resources derive local name/stack separation and the common spare limit.
Actual prepared token/AL/DI relations remain entry facts supplied by the scanner.
No recursive machine run, successful post or final RAM zero is assumed. -/
theorem get_object_atom_whole_resource_execution {context : AssemblyReader.ReaderContext}
    {reader output : AssemblyReader.ReaderState} {st : State} {world : BiosWorld}
    {token : List Byte} {value : Ptr} {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ObjectStack context token reader output value events budget)
    (notOpening : token≠[40])
    (whole : AssemblyReader.ReaderWholeResources reader output (st.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes st reader.finish limit)
    (sourceRoom : 32768+4*reader.eval.data.next+token.length+1<65536)
    (rep : AssemblyReaderRep reader st world) (tokenRep : ScratchTokenRep st (32768+4*reader.eval.data.next) token)
    (destination : (st.regs .di).toNat=32768+4*reader.eval.data.next+token.length)
    (classification : readByteReg st .al=40 ↔ token=[40])
    (code : RuntimeCodeLoaded st) (entry : st.ip=185) (es : st.segments .es=0x7c0)
    (forward : st.flags.direction=false) (zero : readByteReg st .bh=0)
    (cs : st.segments .cs=0x7c0) (ss : st.segments .ss=0x7c0) :
    ∃ (count : Nat) (out : State), ArchitectureCore.Steps count st out ∧ BiosExecution count st out world world events ∧
      ReaderProcedurePost reader output st out world value ∧ ReaderSpareBytes out output.finish limit := by
  have nonempty : token≠[] := by
    cases certificate with
    | atom different nonempty => exact nonempty
    | list child => exact False.elim (notOpening rfl)
  obtain ⟨outputSame,valueSame,eventSame⟩ := AssemblyReader.read_object_atom_exact notOpening
    (AssemblyReader.object_stack_semantics certificate)
  have allowance := AssemblyReader.object_stack_local certificate
  have localRoom : 16≤budget := allowance
  have resources : AssemblyReader.ReaderResources reader (AssemblyReader.internState reader token)
      (st.regs .sp).toNat budget := by rw [←outputSame]; exact whole.resources
  have within : (internName token reader.records reader.finish).finish≤limit := by
    have bound := whole.names.within
    rw [outputSame] at bound
    exact bound
  have separate : limit<(st.regs .sp).toNat-2 := by have bound := whole.names.limitFloor; omega
  obtain ⟨count,out,steps,bios,semantic,post,preserved⟩ := get_object_atom_spare_resource_execution (context := context)
    resources allowance spare separate within sourceRoom whole.names.codeLower whole.names.fieldsBefore
    rep tokenRep nonempty destination classification notOpening code entry es forward zero cs ss
  rw [←eventSame] at bios
  rw [←outputSame,←valueSame] at post
  rw [←outputSame] at preserved
  exact ⟨count,out,steps,bios,post,preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_atom_whole_resource_execution
