import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.ApplyRuntimeReadSpareBios
import SectorLisp.X86.ApplyRuntimePrintSpareBios

namespace SectorLisp.X86

open AssemblyConcrete AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Semantic READ requirements not supplied by uniform stack room. The
final reader is the finite semantic certificate's output. These conditions
contain no CPU state, successful execution or desired machine representation. -/
structure RuntimeReaderLocalResources (semantic : RuntimeEvalState)
    (finalReader : AssemblyReader.ReaderState) (limit : Nat) : Prop where
  heap : finalReader.eval.data.next<8192
  within : finalReader.finish≤limit
  codeLower : 471≤semantic.finish
  fieldsBefore : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish
  scratch : AssemblyReader.ReaderScratchBudget (readerInput semantic) finalReader

/-- Common actual BX=2 fixes teletype page0 and color2. No context
representation hypothesis needs to be independently assumed at this leaf. -/
theorem runtime_call_print_context {semantic : RuntimeEvalState} {before : State}
    {limit reserve : Nat} {environment : Ptr}
    (parent : RuntimeCallPre semantic before limit reserve environment) :
    PrintContextRep ⟨0,2⟩ before := by
  refine ⟨?_,?_⟩
  · change BitVec.ofNat 8 ((before.regs .bx).toNat/256)=0
    rw [parent.bx]
    decide
  · change BitVec.ofNat 8 ((before.regs .bx).toNat/1)=2
    rw [parent.bx]
    decide

/-- Uniform stack/atomic room and semantic READ requirements construct the
existing full ReaderWholeResources predicate. Both table and inclusive spare
floors derive from the shared limit; they are not new machine hypotheses. -/
theorem runtime_call_reader_whole_resources {semantic : RuntimeEvalState}
    {finalReader : AssemblyReader.ReaderState} {before : State} {limit reserve : Nat} {environment : Ptr}
    (parent : RuntimeCallPre semantic before limit reserve environment)
    (requirements : RuntimeReaderLocalResources semantic finalReader limit) :
    AssemblyReader.ReaderWholeResources (readerInput semantic) finalReader (before.regs .sp).toNat reserve limit := by
  have spare := parent.room.spare
  have within := requirements.within
  have floor : limit<(before.regs .sp).toNat-reserve := by omega
  refine ⟨⟨parent.room.lower,parent.room.upper,requirements.heap,?_,parent.room.atomic,requirements.scratch⟩,
    ⟨requirements.codeLower,requirements.fieldsBefore,requirements.within,floor⟩⟩
  omega

/-- Actual READ Apply334 from the uniform input contract. A real finite
reader stack certificate, explicit semantic scratch/name/heap conditions and
independent BIOS firmware preservation suffice. Full reader output metadata,
cache, world/events and the remaining inclusive spare suffix are derived. -/
theorem apply_uniform_runtime_read_bios (firmware : ReaderFirmwareEnvironment)
    {printContext : PrintContext} {semantic : RuntimeEvalState} {finalReader : AssemblyReader.ReaderState}
    {before : State} {limit reserve budget : Nat} {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit reserve (.atom 23) arguments environment)
    (certificate : AssemblyReader.ReadStack readerMachineContext (readerInput semantic) finalReader result events budget)
    (fits : budget≤reserve)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (requirements : RuntimeReaderLocalResources semantic finalReader limit) :
    ∃ count out, BiosExecution count before out semantic.eval.world finalReader.eval.world events ∧
      ApplyProcedurePost semantic.eval finalReader.eval before out result ∧
      RuntimeSpareRep (readerOutput finalReader) out limit ∧
      AssemblyConcrete.Apply readerMachineContext printContext semantic (.atom 23) arguments environment
        (readerOutput finalReader) result events := by
  have whole := runtime_call_reader_whole_resources parent.toRuntimeCallPre requirements
  obtain ⟨count,out,run,post,rep⟩ := apply_runtime_read_spare_bios firmware certificate fits fetched
    parent.representation whole parent.code (by
      have encoded : before.regs .ax=BitVec.ofNat 16 23 := by simpa only [encodePtr] using parent.functionWord
      exact encoded.trans (by decide))
    parent.argumentsWord parent.entry parent.direction parent.cs parent.es parent.ss parent.bx
  have effect : ReadEffect readerMachineContext semantic arguments first environment (readerOutput finalReader) result events :=
    ReadEffect.realized fetched (AssemblyReader.read_stack_semantics certificate)
  exact ⟨count,out,run,post,rep,AssemblyConcrete.Apply.read (by decide) fetched effect⟩

/-- Actual PRINT Apply334 from uniform input. The finite semantic printer
certificate fits the common allowance; stack floors/atomic separation and the
actual teletype context derive from that input. Firmware preservation remains
explicit. No successful CPU result or output representation is a premise. -/
theorem apply_uniform_runtime_print_bios (firmware : PrintFirmwareEnvironment)
    {readerContext : AssemblyReader.ReaderContext} {semantic output : RuntimeEvalState}
    {before : State} {limit allowance reserve : Nat}
    {arguments first rest environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeApplyEntry semantic before limit allowance (.atom 28) arguments environment)
    (certificate : PrintEffectStack ⟨0,2⟩ semantic arguments first environment output result events reserve)
    (fits : reserve≤allowance)
    (fetched : AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) :
    ∃ count out, BiosExecution count before out semantic.eval.world output.eval.world events ∧
      ApplyProcedurePost semantic.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Apply readerContext ⟨0,2⟩ semantic (.atom 28) arguments environment output result events := by
  have spare := parent.room.spare
  have floor : limit<(before.regs .sp).toNat-allowance := by omega
  obtain ⟨count,out,run,post,rep⟩ := apply_runtime_print_spare_bios firmware certificate fits fetched
    parent.argumentsBound parent.representation parent.code parent.cs parent.ss parent.direction parent.bx
    (runtime_call_print_context parent.toRuntimeCallPre) parent.room.lower parent.room.upper floor parent.room.atomic
    (by
      have encoded : before.regs .ax=BitVec.ofNat 16 28 := by simpa only [encodePtr] using parent.functionWord
      exact encoded.trans (by decide)) parent.argumentsWord parent.environmentWord parent.entry
  exact ⟨count,out,run,post,rep,AssemblyConcrete.Apply.print (by decide) fetched (print_effect_stack_erases certificate)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_call_print_context
#print axioms SectorLisp.X86.runtime_call_reader_whole_resources
#print axioms SectorLisp.X86.apply_uniform_runtime_read_bios
#print axioms SectorLisp.X86.apply_uniform_runtime_print_bios
