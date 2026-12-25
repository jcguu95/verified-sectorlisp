import SectorLisp.X86.ReaderAtomAppendResources
import SectorLisp.X86.ReaderStrictAtomObservedRefinement
import SectorLisp.X86.RuntimeReadFirstReturnRefinement
import SectorLisp.X86.GetObjectReaderWholePrefix
import SectorLisp.X86.InternReaderSpareExecution

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Same arbitrary whole READ first return preserves the final atom spare
suffix. Its CALL, scanner return, readonly dispatch and Intern caller tail are
extracted from that observation. Initial append RAM is transported through
those actual instructions, and the actual Intern copy/return lemma supplies
all remaining zero bytes. No post-CALL RAM or successful child post is input. -/
theorem get_object_atom_reader_spare_backward {reader : AssemblyReader.ReaderState}
    {before out : State} {world after : BiosWorld} {count limit : Nat}
    {events : List BiosEvent} {expected : TokenScanResult}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536) (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (spare : ReaderSpareBytes before reader.finish limit) (separate : limit<(before.regs .sp).toNat-10)
    (within : (internName expected.token reader.records reader.finish).finish≤limit)
    (expectedScan : scanToken reader.pending [] reader.eval.world.keys=some expected) (notOpening : expected.token≠[40])
    (appendResources : firstInitialName expected.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish expected.token)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ReaderSpareBytes out (internName expected.token reader.records reader.finish).finish limit := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_object_caller_token_branch assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [←rep.pending,rep.environment]
    exact observed
  have same : result=expected := Option.some.inj (semanticObserved.symm.trans expectedScan)
  subst result
  have prepared := get_object_token_entry_resources rep.evaluation rep.symbols code entry forward cs es ss
    lower upper fields tableSeparate zero world
  obtain ⟨scanRemaining,scanCost,scanTail⟩ := get_object_token_until_call code entry (bios_until_stopped scanRun) scanRun
  have calledRep : AssemblyReaderRep reader (getObjectTokenCall before) world :=
    ⟨prepared.representation,prepared.symbols,prepared.pending.trans rep.pending,rep.environment⟩
  have calledSpare : ReaderSpareBytes (getObjectTokenCall before) reader.finish limit :=
    get_object_token_call_spare_bytes spare rep.evaluation.heap.ds cs ss (by omega) upper (by omega)
  obtain ⟨computed,computedScan,scanCpu,scanBios,scanPost,scanRep,scanTrace,scanNonempty,returnedSpare⟩ :=
    get_token_reader_spare_backward calledSpare (by rw [prepared.stackNat]; omega) assumptions calledRep
      prepared.code prepared.entry room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper
      prepared.fields prepared.tableSeparate prepared.zero scanTail suffixSteps
  have computedSame : computed=expected := Option.some.inj (computedScan.symm.trans expectedScan)
  subst computed
  have callRegs := get_object_token_call_registers before
  have returnedSegments : returned.segments=before.segments := tokenPost.segments.trans callRegs.2.2.1
  have returnedAppend : firstInitialName expected.token reader.records=none →
      InternAppendResources (keyboardEchoState reader.eval expected.cache) returned
        (32768+4*reader.eval.data.next) reader.finish expected.token := by
    intro missing
    have calledResources := get_object_token_call_append_resources (appendResources missing) entry rep.evaluation.heap.ds ss lower upper
    exact get_token_procedure_append_resources assumptions prepared.representation prepared.symbols prepared.code prepared.entry
      room prepared.forward prepared.cs prepared.es prepared.ss prepared.lower prepared.upper prepared.fields
      prepared.tableSeparate prepared.zero scanTail suffixSteps tokenPost calledResources
  have middleSpare : ReaderSpareBytes middle reader.finish limit := by
    refine ⟨returnedSpare.ordered,returnedSpare.bounded,?_⟩
    intro offset above below
    rw [branch.frame.memory,branch.frame.segments]
    exact returnedSpare.bytes offset above below
  have middleSegments : middle.segments=before.segments := branch.frame.segments.trans returnedSegments
  have middleForward : middle.flags.direction=false := branch.frame.direction.trans (tokenPost.direction.trans prepared.forward)
  have returnedZero : readByteReg returned .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [tokenPost.registers .bx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact prepared.zero
  have middleZero : readByteReg middle .bh=0 := by
    simpa only [readByteReg,branch.frame.registers] using returnedZero
  have start : (middle.regs .cx).toNat=32768+4*reader.eval.data.next := by
    rw [branch.representation.heap.frontier,encodeCell_toNat branch.representation.heap.capacity]
    rfl
  have destination : (middle.regs .di).toNat=32768+4*reader.eval.data.next+expected.token.length := by
    rw [branch.destination]
    simp only [BitVec.toNat_ofNat]
    have bound := branch.token.bound
    omega
  have countBound : expected.token.length+1<65536 := by have bound := branch.token.bound; omega
  have boundary : internCallerBoundary middle=internCallerBoundary before := by
    funext current
    unfold internCallerBoundary
    rw [middleStack]
  have actualTail : BiosExecutionUntil (internCallerBoundary middle) remaining middle out next after tailEvents := by
    rw [boundary]
    exact callerTail
  have internEntry : middle.ip=189 := by simpa only [if_neg notOpening] using branch.entry
  obtain ⟨internPost,worldSame,eventSame,preserved⟩ := intern_reader_spare_caller_return middleSpare
    (by rw [middleStack]; omega) within branch.representation branch.token branch.symbols
    (by intro empty; simp only [empty,List.length_nil] at nonempty; omega)
    start destination countBound branch.code internEntry
    ((congrFun middleSegments .es).trans es) middleForward middleZero
    ((congrFun middleSegments .cs).trans cs) ((congrFun middleSegments .ss).trans ss)
    (by rw [middleStack]; omega) (by rw [middleStack]; exact upper)
    (by intro symbol car cdr defined; rw [middleStack]; have bound := fields symbol car cdr defined; omega)
    (Or.inr (by rw [middleStack]; omega)) (by rw [middleStack]; omega)
    (fun missing => get_object_append_resources (returnedAppend missing) branch.frame) actualTail
  exact preserved

/-- The non-opening atom branch discharges the actual uniform READ observed
motive. WholeResources/initial spare independently derive scratch, table and
all missing-name append inputs. Pure scan uniqueness aligns the actual result
with the finite original scan; complete reader post/final spare/exact effects
follow from the SAME arbitrary whole trace. Opening/list/general backward
remain OPEN. READ Apply integration still needs the owner r320 entry repair. -/
theorem reader_atom_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader : AssemblyReader.ReaderState} {result : TokenScanResult} {limit budget : Nat}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (notOpening : result.token≠[40]) (allowance : AssemblyReader.localStackAllowance≤budget) :
    ReaderReadObservedGoal reader (readerAtomState readerMachineContext reader result) limit budget
      (readerAtomValue reader result) (AssemblyReader.scanEvents readerMachineContext reader result) := by
  exact reader_strict_atom_stack_observed_goal firmware observedScan notOpening allowance

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_atom_append_resources_of_whole
#print axioms SectorLisp.X86.get_object_atom_reader_spare_backward
#print axioms SectorLisp.X86.reader_atom_stack_observed_goal
