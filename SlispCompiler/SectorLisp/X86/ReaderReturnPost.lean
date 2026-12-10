import SectorLisp.X86.GetObjectAtomReaderBackward
import SectorLisp.X86.GetListEmptyReaderBackward

namespace SectorLisp.X86

/-- Common full reader procedure return contract. Semantic derivations and
actual executions are separate hypotheses of composition theorems; this
structure alone is neither a reader implementation nor a successful-run oracle.
The saved-word frame covers recursive callers' saved head and return words. -/
structure ReaderReturnPost (input output : AssemblyReader.ReaderState)
    (before out : State) (after : BiosWorld) (value : Ptr) : Prop where
  representation : AssemblyReaderRep output out after
  code : RuntimeCodeLoaded out
  result : out.regs .ax=encodePtr value
  resultBound : PtrInHeap output.eval.data.next value
  returned : out.ip=loadWord before .ss (before.regs .sp)
  stack : out.regs .sp=before.regs .sp+2
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset
  registers : ∀ reg, reg≠.ax → reg≠.dx → reg≠.sp → reg≠.bp → reg≠.si → reg≠.di → out.regs reg=before.regs reg

/-- The complete atomic machine post and derived reader representation supply
all common return fields, including the computed atom-code bound. -/
theorem reader_atom_return_post {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before out : State} {after : BiosWorld} {result : TokenScanResult}
    (rep : AssemblyReaderRep (readerAtomState context reader result) out after)
    (post : GetObjectAtomPost reader.eval before out after reader.records reader.finish result) :
    ReaderReturnPost reader (readerAtomState context reader result) before out after (readerAtomValue reader result) := by
  exact ⟨rep,post.code,post.result,post.resultBound,post.returned,post.stack,post.segments,
    post.direction,post.interrupt,post.trap,post.caller,post.registers⟩

/-- The complete NIL branch supplies the same contract; it leaves the
semantic heap/name table intact and returns the actual encoded NIL word. -/
theorem reader_empty_return_post {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before out : State} {after : BiosWorld} {result : TokenScanResult}
    (rep : AssemblyReaderRep (AssemblyReader.scanState context reader result) out after)
    (post : GetListEmptyPost reader.eval before out after reader.records reader.finish result) :
    ReaderReturnPost reader (AssemblyReader.scanState context reader result) before out after (.atom 0) := by
  exact ⟨rep,post.code,post.resultWord,by change (0 : Nat)<32768; decide,post.returned,post.stack,
    post.segments,post.direction,post.interrupt,post.trap,post.caller,post.registers⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_atom_return_post
#print axioms SectorLisp.X86.reader_empty_return_post
