import SectorLisp.X86.GetObjectScanEvents
import SectorLisp.X86.GetObjectCallerTokenBranch
import SectorLisp.X86.GetObjectAtomSegmentedBackward

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

def readerAtomState (context : AssemblyReader.ReaderContext)
    (reader : AssemblyReader.ReaderState) (result : TokenScanResult) : AssemblyReader.ReaderState :=
  AssemblyReader.internState (AssemblyReader.scanState context reader result) result.token

def readerAtomValue (reader : AssemblyReader.ReaderState) (result : TokenScanResult) : Ptr :=
  .atom (internName result.token reader.records reader.finish).symbol

/-- A computed non-opening scan gives a finite pure READ derivation. Empty
names are excluded by the scanner theorem, rather than an extra syntax rule. -/
theorem reader_atom_derivation {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {result : TokenScanResult}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (notOpening : result.token≠[BitVec.ofNat 8 40]) :
    AssemblyReader.Read context reader (readerAtomState context reader result)
      (readerAtomValue reader result) (AssemblyReader.scanEvents context reader result) := by
  have nonempty : result.token≠[] := by
    intro empty
    have positive := scan_token_nonempty observed
    simp only [empty,List.length_nil] at positive
    exact Nat.lt_irrefl 0 positive
  simpa only [readerAtomState,readerAtomValue,AssemblyReader.scanState,List.append_nil] using
    (AssemblyReader.Read.token (context := context) (st := reader) (result := result) observed
      (AssemblyReader.ReadObject.atom (context := context)
        (st := AssemblyReader.scanState context reader result) (token := result.token) notOpening nonempty))

/-- RAM/table/cache/pending facts come from the full machine atom post.
The exact semantic derivation and same actual events force the BIOS world.
This bridge preserves original partial atomic fields and computed internName. -/
theorem assembly_reader_atom_return_rep {context : AssemblyReader.ReaderContext}
    {reader : AssemblyReader.ReaderState} {before out : State} {world after : BiosWorld}
    {count : Nat} {events : List BiosEvent} {result : TokenScanResult}
    (initial : AssemblyReaderRep reader before world)
    (semantic : AssemblyReader.Read context reader (readerAtomState context reader result)
      (readerAtomValue reader result) events)
    (machine : BiosExecution count before out world after events)
    (post : GetObjectAtomPost reader.eval before out after reader.records reader.finish result) :
    AssemblyReaderRep (readerAtomState context reader result) out after := by
  have replay : observeBiosEvents world events=some (readerAtomState context reader result).eval.world := by
    rw [← initial.environment]
    exact AssemblyReader.read_world_observed semantic
  have worldSame : after=(readerAtomState context reader result).eval.world :=
    Option.some.inj ((bios_execution_observed machine).symm.trans replay)
  exact ⟨⟨post.representation.heap,post.representation.atomic,post.representation.cache⟩,
    post.symbols,post.pending,worldSame.symm⟩

/-- ONE arbitrary whole READ182 first-caller-return computes the scanner
result. For its non-opening branch, that same trace derives a pure READ atom,
complete reader representation, exact encoded atom and original caller post.
All scan/return/dispatch/Intern segments are extracted, not supplied.
Opening-token traces remain admitted for the later recursive-list proof.
Append resources are initial-RAM obligations only for computed missing atoms. -/
theorem get_object_atom_reader_backward {reader : AssemblyReader.ReaderState}
    {before out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (room : 32768+4*reader.eval.data.next+world.keys.length+1<65536)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 522≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, reader.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-10)
    (tableSeparate : reader.finish<(before.regs .sp).toNat-10) (zero : readByteReg before .bh=0)
    (appendResources : ∀ candidate : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some candidate → candidate.token≠[40] →
      firstInitialName candidate.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish candidate.token)
    (run : BiosExecutionUntil (internCallerBoundary before) count before out world after events) :
    ∃ result : TokenScanResult,
      scanToken reader.pending [] reader.eval.world.keys=some result ∧
      (result.token≠[40] →
        AssemblyReader.Read (tokenReaderContext before) reader
          (readerAtomState (tokenReaderContext before) reader result) (readerAtomValue reader result) events ∧
        AssemblyReaderRep (readerAtomState (tokenReaderContext before) reader result) out after ∧
        out.regs .ax=encodePtr (readerAtomValue reader result) ∧
        GetObjectAtomPost reader.eval before out after reader.records reader.finish result ∧
        events=AssemblyReader.scanEvents (tokenReaderContext before) reader result) := by
  obtain ⟨scanCount,remaining,stopped,returned,middle,next,scanEvents,tailEvents,result,
      cost,eventOrder,scanRun,suffixSteps,dispatchSteps,prefixRun,callerTail,observed,
      tokenPost,branch,returnedEntry,returnedStack,middleStack,classification,nonempty,lastKey⟩ :=
    get_object_caller_token_branch assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero run
  have semanticObserved : scanToken reader.pending [] reader.eval.world.keys=some result := by
    rw [← rep.pending,rep.environment]
    exact observed
  refine ⟨result,semanticObserved,?_⟩
  intro notOpening
  have internEntry : middle.ip=189 := by simpa only [if_neg notOpening] using branch.entry
  have actualAppend : ∀ candidate : TokenScanResult,
      scanToken (readByteReg before .dl) [] world.keys=some candidate →
      firstInitialName candidate.token reader.records=none →
      GetObjectAppendResources reader.eval before (32768+4*reader.eval.data.next) reader.finish candidate.token := by
    intro candidate candidateObserved missing
    have same : candidate=result := Option.some.inj (candidateObserved.symm.trans observed)
    subst candidate
    exact appendResources result semanticObserved notOpening missing
  obtain ⟨atomicResult,atomicObserved,atomicNotOpening,steps,bios,post,tailEmpty⟩ :=
    get_object_atom_segmented_backward assumptions rep.evaluation rep.symbols code entry room forward
      cs es ss lower upper fields tableSeparate zero actualAppend scanRun suffixSteps dispatchSteps internEntry callerTail
  have same : atomicResult=result := Option.some.inj (atomicObserved.symm.trans observed)
  subst atomicResult
  have eventSame : events=scanEvents := by rw [eventOrder,tailEmpty,List.append_nil]
  rw [← cost] at steps bios
  rw [← eventSame] at bios
  obtain ⟨computed,computedScan,trace⟩ := get_object_scan_events assumptions rep.evaluation rep.symbols
    code entry room forward cs es ss lower upper fields tableSeparate zero scanRun
  have computedSame : computed=result := Option.some.inj (computedScan.symm.trans observed)
  subst computed
  have semanticTrace : events=AssemblyReader.scanEvents (tokenReaderContext before) reader result := by
    rw [eventSame]
    simpa only [AssemblyReader.scanEvents,rep.environment] using trace
  have semanticRun : AssemblyReader.Read (tokenReaderContext before) reader
      (readerAtomState (tokenReaderContext before) reader result) (readerAtomValue reader result) events := by
    rw [semanticTrace]
    exact reader_atom_derivation semanticObserved notOpening
  have represented := assembly_reader_atom_return_rep rep semanticRun bios post
  exact ⟨semanticRun,represented,post.result,post,semanticTrace⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_atom_derivation
#print axioms SectorLisp.X86.assembly_reader_atom_return_rep
#print axioms SectorLisp.X86.get_object_atom_reader_backward
