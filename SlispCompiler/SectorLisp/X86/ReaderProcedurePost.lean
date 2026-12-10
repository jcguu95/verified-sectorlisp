import SectorLisp.X86.ReaderReturnPost

namespace SectorLisp.X86

/-- General reader return contract. Cons updates CX to the new heap frontier,
so only BX is preserved among the general registers; heap/cache/lookahead
registers are governed by the full representation relation. Atomic and NIL
returns satisfy this contract through their stronger existing frame.
This structure is a postcondition, not an execution or termination oracle. -/
structure ReaderProcedurePost (input output : AssemblyReader.ReaderState)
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
  bx : out.regs .bx=before.regs .bx

/-- Existing stronger atomic/NIL returns are valid general reader returns.
The reverse implication is intentionally absent: nonempty lists allocate. -/
theorem reader_procedure_post_of_strong {input output : AssemblyReader.ReaderState}
    {before out : State} {after : BiosWorld} {value : Ptr}
    (post : ReaderReturnPost input output before out after value) :
    ReaderProcedurePost input output before out after value := by
  exact ⟨post.representation,post.code,post.result,post.resultBound,post.returned,post.stack,
    post.segments,post.direction,post.interrupt,post.trap,post.caller,
    post.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_procedure_post_of_strong
