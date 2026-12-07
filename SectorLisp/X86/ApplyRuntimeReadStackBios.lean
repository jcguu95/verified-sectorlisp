import SectorLisp.AssemblyConcreteReaderBudget
import SectorLisp.X86.RuntimeEvalRep
import SectorLisp.X86.ApplyReadBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The selected finite ReadStack reserve fits a larger input allowance.
The real eleven-instruction Apply prefix and full reader execute under the
unchanged whole-resource, spare-byte and independent firmware conditions. -/
theorem apply_runtime_read_stack_bios (firmware : ReaderFirmwareEnvironment)
    {semantic : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState} {before : State}
    {arguments first rest result : Ptr} {events : List BiosEvent}
    {budget reserve limit : Nat}
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput semantic) finalReader result events budget)
    (fits : budget≤reserve)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (rep : RuntimeEvalRep semantic before)
    (whole : AssemblyReader.ReaderWholeResources (readerInput semantic) finalReader (before.regs .sp).toNat reserve limit)
    (spare : ReaderSpareBytes before semantic.finish limit) (code : RuntimeCodeLoaded before)
    (operatorWord : before.regs .ax=23) (argumentsWord : before.regs .si=encodePtr arguments)
    (entry : before.ip=334) (direction : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0)
    (ss : before.segments .ss=0x7c0) (bx : before.regs .bx=2) :
    ∃ count out, BiosExecution count before out semantic.eval.world finalReader.eval.world events ∧
      ApplyProcedurePost semantic.eval finalReader.eval before out result ∧
      RuntimeEvalRep (readerOutput finalReader) out ∧ ReaderSpareBytes out finalReader.finish limit := by
  have actualWhole := reader_whole_resources_smaller whole fits
  obtain ⟨readerSteps,out,bios,post,readerRep,remaining,logical⟩ :=
    apply_read_bios_from_reader firmware certificate actualWhole spare (runtime_rep_read_input rep)
      fetched operatorWord argumentsWord code entry direction cs es ss bx false
  exact ⟨11+readerSteps,out,bios,post,runtime_rep_from_reader readerRep,remaining⟩

/-- The concrete leaf witness exposes its semantic final reader and reserve,
then supplies a genuine actual Apply run for every represented input meeting
the larger allowance. No successful child machine state is a premise. -/
theorem apply_concrete_read_stack_bios (firmware : ReaderFirmwareEnvironment)
    {semantic output : RuntimeEvalState} {arguments first callerEnvironment result : Ptr}
    {events : List BiosEvent} {budget : Nat}
    (certificate : ReadEffectStack readerMachineContext semantic arguments first callerEnvironment output result events budget) :
    ∃ finalReader : AssemblyReader.ReaderState, output=readerOutput finalReader ∧
      AssemblyReader.ReadStack readerMachineContext (readerInput semantic) finalReader result events budget ∧
      ∀ (before : State) (reserve limit : Nat), budget≤reserve → RuntimeEvalRep semantic before →
        AssemblyReader.ReaderWholeResources (readerInput semantic) finalReader (before.regs .sp).toNat reserve limit →
        ReaderSpareBytes before semantic.finish limit → RuntimeCodeLoaded before →
        before.regs .ax=23 → before.regs .si=encodePtr arguments → before.ip=334 →
        before.flags.direction=false → before.segments .cs=0x7c0 → before.segments .es=0x7c0 →
        before.segments .ss=0x7c0 → before.regs .bx=2 →
        ∃ count out, BiosExecution count before out semantic.eval.world output.eval.world events ∧
          ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeEvalRep output out ∧
          ReaderSpareBytes out output.finish limit := by
  have witness : ∃ (finalReader : AssemblyReader.ReaderState) (rest : Ptr),
      output=readerOutput finalReader ∧
      AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      AssemblyReader.ReadStack readerMachineContext (readerInput semantic) finalReader result events budget := by
    cases certificate with
    | realized fetched reader =>
      exact ⟨_,_,rfl,fetched,reader⟩
  obtain ⟨finalReader,rest,equal,fetched,read⟩ := witness
  refine ⟨finalReader,equal,read,?_⟩
  intro before reserve limit fits rep whole spare code operatorWord argumentsWord entry direction cs es ss bx
  rw [equal]
  exact apply_runtime_read_stack_bios firmware read fits fetched rep whole spare code
    operatorWord argumentsWord entry direction cs es ss bx

/-- The concrete Apply READ annotation uses max16 of its policy reserve.
A fitting leaf certificate therefore discharges the actual local stack bound
under that exact allowance; every other reader requirement remains explicit. -/
theorem apply_concrete_read_stack_fits_bios (firmware : ReaderFirmwareEnvironment)
    {policy : StackPolicy} {semantic output : RuntimeEvalState}
    {arguments first callerEnvironment result : Ptr} {events : List BiosEvent}
    (fits : ReadStackFits policy readerMachineContext semantic arguments first callerEnvironment output result events) :
    ∃ finalReader : AssemblyReader.ReaderState, output=readerOutput finalReader ∧
      ∀ (before : State) (limit : Nat), RuntimeEvalRep semantic before →
        AssemblyReader.ReaderWholeResources (readerInput semantic) finalReader (before.regs .sp).toNat
          (max 16 (policy.readReserve semantic arguments)) limit →
        ReaderSpareBytes before semantic.finish limit → RuntimeCodeLoaded before →
        before.regs .ax=23 → before.regs .si=encodePtr arguments → before.ip=334 →
        before.flags.direction=false → before.segments .cs=0x7c0 → before.segments .es=0x7c0 →
        before.segments .ss=0x7c0 → before.regs .bx=2 →
        ∃ count out, BiosExecution count before out semantic.eval.world output.eval.world events ∧
          ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeEvalRep output out ∧
          ReaderSpareBytes out output.finish limit := by
  obtain ⟨budget,certificate,bounded⟩ := fits
  obtain ⟨finalReader,equal,reader,execution⟩ := apply_concrete_read_stack_bios firmware certificate
  refine ⟨finalReader,equal,?_⟩
  intro before limit rep whole spare code operatorWord argumentsWord entry direction cs es ss bx
  exact execution before (max 16 (policy.readReserve semantic arguments)) limit
    (Nat.le_trans bounded (Nat.le_max_right _ _)) rep whole spare code
    operatorWord argumentsWord entry direction cs es ss bx

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_runtime_read_stack_bios
#print axioms SectorLisp.X86.apply_concrete_read_stack_bios
#print axioms SectorLisp.X86.apply_concrete_read_stack_fits_bios
