import SectorLisp.X86.GetObjectAtomReaderBackward
import SectorLisp.X86.BiosExecutionFirstStop

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Computed non-opening READ success and finite firmware supply construct
an actual first-caller-return execution. The first return is extracted from
the finite actual witness, not postulated. Independent preservation conditions
then verify that same prefix against the pure Read derivation, full reader
state, encoded atom, exact I/O and original caller post. Initial append bounds
are required only for this computed token when absent from the old table. -/
theorem get_object_atom_reader_forward {reader : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult}
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (notOpening : result.token≠[40])
    (appendResources : firstInitialName result.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish result.token) :
    ∃ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      BiosExecutionUntil (internCallerBoundary before) count before out world after events ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events ∧
      AssemblyReader.Read (tokenReaderContext before) reader
        (readerAtomState (tokenReaderContext before) reader result) (readerAtomValue reader result) events ∧
      AssemblyReaderRep (readerAtomState (tokenReaderContext before) reader result) out after ∧
      out.regs .ax=encodePtr (readerAtomValue reader result) ∧
      GetObjectAtomPost reader.eval before out after reader.records reader.finish result ∧
      events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
  have machineObserved : scanToken (readByteReg before .dl) [] world.keys=some result := by
    rw [rep.pending,← rep.environment]
    exact observed
  obtain ⟨fullCount,fullOut,fullWorld,fullEvents,fullSteps,fullRun,fullPost⟩ :=
    get_object_atom_forward supply assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero machineObserved notOpening appendResources
  have endpoint : internCallerBoundary before fullOut := fullPost.stack
  obtain ⟨count,out,after,events,bounded,run,steps,bios⟩ :=
    bios_execution_first_stop_exists (halt := internCallerBoundary before) fullRun endpoint
  have allAppend : ∀ candidate : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish candidate.token := by
    intro candidate candidateObserved candidateNonOpening missing
    have same : candidate=result := Option.some.inj (candidateObserved.symm.trans observed)
    subst candidate
    exact appendResources missing
  obtain ⟨computed,computedScan,atomic⟩ := get_object_atom_reader_backward assumptions rep code entry room forward
    cs es ss lower upper fields tableSeparate zero allAppend run
  have same : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  obtain ⟨semantic,represented,value,post,trace⟩ := atomic notOpening
  exact ⟨count,out,after,events,run,steps,bios,semantic,represented,value,post,trace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_atom_reader_forward
