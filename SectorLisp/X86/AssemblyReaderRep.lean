import SectorLisp.AssemblyReadWorld
import SectorLisp.X86.GetTokenScanFinish

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Reader state representation includes the external BIOS world as well as
RAM/cache, ordered name-table records and actual DL lookahead. Atomic fields
remain the evaluator's partial typed view; no new fields are fabricated. -/
structure AssemblyReaderRep (semantic : AssemblyReader.ReaderState)
    (machine : State) (world : BiosWorld) : Prop where
  evaluation : EvalMemoryRep semantic.eval machine
  symbols : SymbolScanRep machine 0 semantic.records semantic.finish
  pending : readByteReg machine .dl = semantic.pending
  environment : semantic.eval.world = world

/-- Frame composition bridge for a scan return. The token return post supplies
RAM/cache/table facts, while the same actual execution and proved event match
force the entire external world. Full procedure inversion derives these inputs
in the following module rather than assuming a successful semantic reader. -/
theorem assembly_reader_scan_return_rep {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before stopped out : State}
    {world after : BiosWorld} {scratch count : Nat} {result : TokenScanResult}
    {events : List BiosEvent}
    (initial : AssemblyReaderRep reader before world)
    (observed : scanToken reader.pending [] reader.eval.world.keys = some result)
    (post : GetTokenScanReturnPost reader.eval before stopped out after scratch
      reader.records reader.finish result)
    (machine : BiosExecution count before out world after events)
    (trace : events = AssemblyReader.scanEvents context reader result) :
    AssemblyReaderRep (AssemblyReader.scanState context reader result) out after := by
  have replay : observeBiosEvents world events =
      some (AssemblyReader.scanState context reader result).eval.world := by
    rw [trace,← initial.environment]
    exact AssemblyReader.scan_state_observed observed
  have worldSame : after = (AssemblyReader.scanState context reader result).eval.world :=
    Option.some.inj ((bios_execution_observed machine).symm.trans replay)
  refine ⟨⟨post.representation.heap,post.representation.atomic,post.representation.cache⟩,
    post.symbols,post.pending,worldSame.symm⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.assembly_reader_scan_return_rep
