import SlispCompiler.Correctness.FullImageGetTokenRepeatDomain
import SlispCompiler.Correctness.FullImageGetTokenScannerBoundary
import SlispCompiler.Correctness.FullImageGetTokenKeyboardLoopBoundary
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Pending-byte preserving NEXT domain, aided by Muse Spark and Codex. -/
/-- A real available-key loop plus actual scanner prefix yields the NEXT
keyboard domain with one less allowance. Heap/cache/queue and live memory
are carried through actual BIOS executions, not recreated between iterations. -/
theorem FullImageTokenKeyboardDomain.repeat_boundary {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch allowance : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte} {key : BiosKey} {remaining : List BiosKey}
    (compiled : Full.compile text = .ok image)
    (domain : FullImageTokenKeyboardDomain image semantic before limit reserve target scratch world cursor token (allowance+1))
    (future : 1≤allowance)
    (available : world.keys = key :: remaining)
    (loop : (readByteReg before .dl).toNat ≤ 32 ∨
      (41 < (readByteReg before .dl).toNat ∧ 41 < (normalizeEchoByte key.ascii).toNat)) :
    ∃ out count requests, SectorLisp.X86.BiosExecution count before out world
        {world with keys := remaining,teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      FullImageTokenKeyboardDomain image (fullImageKeyboardCachedSemantic semantic key.word) out
        limit reserve target scratch {world with keys := remaining,teletype := world.teletype++requests}
        (cursor+2) (if (normalizeEchoByte key.ascii).toNat ≤ 32 then token else token++[normalizeEchoByte key.ascii]) allowance ∧
      out.regs .sp = before.regs .sp ∧ loadWord out .ds 0xfffe = loadWord before .ds 0xfffe ∧
      loadWord out .ss (out.regs .sp) = loadWord before .ss (before.regs .sp) ∧
      readByteReg out .dl = normalizeEchoByte key.ascii ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      (32 < (normalizeEchoByte key.ascii).toNat → BitVec.ofNat 8 (out.regs .si).toNat = normalizeEchoByte key.ascii) ∧ loadWord out .ds 0xfffc=loadWord before .ds 0xfffc := by
  obtain ⟨next,middle,firstCount,requests,nextFound,first,_,middlePre,middleQueue,middleToken,middleIp,middleDi,middleSp,_,_,_,dl,buffer,word,characters,_,middleBoundary⟩ :=
    fullCompile_getToken_keyboard_loop_boundary compiled domain.resources domain.covered domain.keyboard domain.found domain.entry
      domain.tokenRep domain.high available loop
  have room : scratch+token.length+1 < 65532 := by have h := domain.room;omega
  have safe : (middle.regs .di).toNat ≤ (loadWord middle .ds 0xfffe).toNat := by
    rw [middleDi,buffer];have h := domain.buffer;omega
  have middleScratch : 32768+4*(fullImageKeyboardCachedSemantic semantic key.word).eval.data.next ≤ (middle.regs .di).toNat := by
    rw [middleDi];exact domain.heapScratch
  obtain ⟨actual,out,secondCount,actualFound,second,_,outPre,outQueue,outIp,outToken,outDi,outSp,outDl,outBuffer,caller,outSaved,outBoundary⟩ :=
    fullCompile_getToken_scanner_boundary compiled middlePre middleQueue nextFound middleIp middleToken
      (middleDi.trans domain.destination) room middleScratch safe
  have actualEq : actual = target := by rw [domain.found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  rw [dl] at outToken outDi
  let nextToken := if (normalizeEchoByte key.ascii).toNat ≤ 32 then token else token++[normalizeEchoByte key.ascii]
  have lengthBounds : token.length ≤ nextToken.length ∧ nextToken.length ≤ token.length+1 := by
    unfold nextToken;split <;> simp [List.length_append] <;> omega
  have outDestination : out.regs .di = BitVec.ofNat 16 (scratch+nextToken.length) := by
    rw [outDi,middleDi,domain.destination]
    by_cases space : (normalizeEchoByte key.ascii).toNat ≤ 32
    · simp [nextToken,space]
    · simpa [nextToken,space,List.length_append,Nat.add_assoc] using BitVec.ofNat_add_ofNat (scratch+token.length) 1
  have beforeNat : (before.regs .di).toNat = scratch+token.length := by
    rw [domain.destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h := domain.room;omega)]
  have outNat : (out.regs .di).toNat = scratch+nextToken.length := by
    rw [outDestination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have h := domain.room;omega)]
  have finalSp := outSp.trans middleSp
  have finalBuffer := outBuffer.trans buffer
  have outDomain : FullImageTokenKeyboardDomain image (fullImageKeyboardCachedSemantic semantic key.word) out
      limit reserve target scratch {world with keys := remaining,teletype := world.teletype++requests} (cursor+2) nextToken allowance := by
    refine ⟨outPre,domain.covered,outQueue,domain.found,outIp,outToken,domain.high,outDestination,?_,?_,?_,?_⟩
    · rw [outNat];have h := domain.heapScratch;rw [beforeNat] at h;exact Nat.le_trans h (by omega)
    · have h := domain.room;omega
    · rw [outNat,finalBuffer];have h := domain.buffer;rw [beforeNat] at h;omega
    · rw [finalSp];exact domain.upper
  have finalWord : loadWord out .ss (out.regs .sp) = loadWord before .ss (before.regs .sp) := by
    rw [outSp]
    exact (caller (middle.regs .sp) (by rw [middleSp];have h := domain.upper;omega)).trans word
  refine ⟨out,firstCount+secondCount,requests,by simpa using bios_execution_append first second,
    outDomain,finalSp,finalBuffer,finalWord,outDl.trans dl,characters,?_,outBoundary.trans middleBoundary⟩
  intro nonspace
  rw [dl] at outSaved
  exact outSaved nonspace
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageTokenKeyboardDomain.repeat_boundary
