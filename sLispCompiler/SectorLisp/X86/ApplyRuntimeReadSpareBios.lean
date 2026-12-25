import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.ApplyRuntimeReadStackBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Full READ returns the updated runtime state and the remaining inclusive
zero suffix through the same limit. The reader's semantic scratch, heap and
namespace bounds remain explicit and its firmware is independent. -/
theorem apply_runtime_read_spare_bios (firmware : ReaderFirmwareEnvironment)
    {semantic : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState} {before : State}
    {arguments first rest result : Ptr} {events : List BiosEvent} {budget reserve limit : Nat}
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput semantic) finalReader result events budget)
    (fits : budget≤reserve) (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (rep : RuntimeSpareRep semantic before limit)
    (whole : AssemblyReader.ReaderWholeResources (readerInput semantic) finalReader (before.regs .sp).toNat reserve limit)
    (code : RuntimeCodeLoaded before) (operatorWord : before.regs .ax=23)
    (argumentsWord : before.regs .si=encodePtr arguments) (entry : before.ip=334)
    (direction : before.flags.direction=false) (cs : before.segments .cs=0x7c0)
    (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0) (bx : before.regs .bx=2) :
    ∃ count out, BiosExecution count before out semantic.eval.world finalReader.eval.world events ∧
      ApplyProcedurePost semantic.eval finalReader.eval before out result ∧
      RuntimeSpareRep (readerOutput finalReader) out limit := by
  obtain ⟨count,out,bios,post,runtime,remaining⟩ := apply_runtime_read_stack_bios firmware certificate fits fetched
    rep.runtime whole rep.spare code operatorWord argumentsWord entry direction cs es ss bx
  exact ⟨count,out,bios,post,⟨runtime,remaining⟩⟩

theorem apply_concrete_read_spare_fits_bios (firmware : ReaderFirmwareEnvironment)
    {policy : StackPolicy} {semantic output : RuntimeEvalState}
    {arguments first callerEnvironment result : Ptr} {events : List BiosEvent}
    (fits : ReadStackFits policy readerMachineContext semantic arguments first callerEnvironment output result events) :
    ∃ finalReader : AssemblyReader.ReaderState, output=readerOutput finalReader ∧
      ∀ (before : State) (limit : Nat), RuntimeSpareRep semantic before limit →
        AssemblyReader.ReaderWholeResources (readerInput semantic) finalReader (before.regs .sp).toNat
          (max 16 (policy.readReserve semantic arguments)) limit →
        RuntimeCodeLoaded before → before.regs .ax=23 → before.regs .si=encodePtr arguments → before.ip=334 →
        before.flags.direction=false → before.segments .cs=0x7c0 → before.segments .es=0x7c0 →
        before.segments .ss=0x7c0 → before.regs .bx=2 →
        ∃ count out, BiosExecution count before out semantic.eval.world output.eval.world events ∧
          ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit := by
  obtain ⟨finalReader,equal,execution⟩ := apply_concrete_read_stack_fits_bios firmware fits
  refine ⟨finalReader,equal,?_⟩
  intro before limit rep whole code operatorWord argumentsWord entry direction cs es ss bx
  obtain ⟨count,out,bios,post,runtime,remaining⟩ := execution before limit rep.runtime whole rep.spare code
    operatorWord argumentsWord entry direction cs es ss bx
  exact ⟨count,out,bios,post,⟨runtime,remaining⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_runtime_read_spare_bios
#print axioms SectorLisp.X86.apply_concrete_read_spare_fits_bios
