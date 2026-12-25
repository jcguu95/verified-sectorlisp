import SectorLisp.X86.GetListHeadReturnBridge
import SectorLisp.X86.GetListTailEntryResources
import SectorLisp.AssemblyReadHeap

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- After reading the head, the semantic frame derives preservation of the
partial atomic domain and the actual return frame restores stack/segments/BX.
These supply the real PUSH298/CALL299 recursive entry and complete reader Rep.
The updated name-table bound is an explicit resource condition on the computed
head state, since interning the head may grow that table. No old table size is
silently reused and no recursive result or execution is supplied here. -/
theorem get_list_head_tail_entry {context : AssemblyReader.ReaderContext}
    {input output : AssemblyReader.ReaderState} {before called headReturn : State}
    {world after : BiosWorld} {scratch : Nat} {token : List Byte} {head : Ptr} {headEvents : List BiosEvent}
    (pre : GetListObjectEntryPost input.eval before called scratch token input.records input.finish world)
    (headSemantic : AssemblyReader.ReadObject context token input output head headEvents)
    (post : ReaderProcedurePost input output called headReturn after head)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 526≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-14)
    (tableSeparate : output.finish<(before.regs .sp).toNat-14) (bx : before.regs .bx=2) :
    GetListTailEntryPost output.eval headReturn (getListTailCall headReturn)
      head output.records output.finish after ∧
      AssemblyReaderRep output (getListTailCall headReturn) after := by
  have bridge := get_list_head_return_bridge pre post
  have heapFrame := AssemblyReader.read_object_heap_frame headSemantic
  have newFields : ∀ symbol car cdr, output.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(headReturn.regs .sp).toNat-14 := by
    intro symbol car cdr defined
    rw [heapFrame.2.2] at defined
    rw [bridge.stack]
    exact fields symbol car cdr defined
  have zero : readByteReg headReturn .bh=0 := by
    change BitVec.ofNat 8 ((headReturn.regs .bx).toNat / 256) = 0
    rw [bridge.bx,bx]
    decide
  have tailEntry := get_list_tail_entry_resources bridge.representation.evaluation bridge.representation.symbols
    bridge.code bridge.entry bridge.headWord bridge.headBound (bridge.direction.trans forward)
    ((congrFun bridge.segments .cs).trans cs) ((congrFun bridge.segments .es).trans es)
    ((congrFun bridge.segments .ss).trans ss) (by rw [bridge.stack]; exact lower)
    (by rw [bridge.stack]; exact upper) newFields (by rw [bridge.stack]; exact tableSeparate) zero after
  have pending : readByteReg (getListTailCall headReturn) .dl=output.pending :=
    tailEntry.pending.trans bridge.representation.pending
  exact ⟨tailEntry,⟨tailEntry.representation,tailEntry.symbols,pending,bridge.representation.environment⟩⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_head_tail_entry
