import SlispCompiler.Correctness.FullImageGetTokenLookBios
import SlispCompiler.Correctness.FullImageGetTokenBufferBios
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual repeatable scanner entry to keyboard BIOS prefix.
Aided by Muse Spark and Codex. -/
private theorem store_buffer_word {before : State}
    (ds : before.segments .ds = 0x7c0) (es : before.segments .es = 0x7c0)
    (below : (before.regs .di).toNat < 65534) :
    loadWord (getTokenStore before) .ds 0xfffe = loadWord before .ds 0xfffe := by
  have point : (physical (before.segments .ds) 0xfffe).toNat = 31744+65534 := by rw [ds,physical_boot_toNat];rfl
  have next : (physical (before.segments .ds) 0xfffe+1).toNat = 31744+65535 := by
    rw [address_next_toNat (by rw [point];omega),point]
  have target : (physical (before.segments .es) (before.regs .di)).toNat = 31744+(before.regs .di).toNat := by rw [es,physical_boot_toNat]
  have apart : physical (before.segments .ds) 0xfffe ≠ physical (before.segments .es) (before.regs .di) := by
    intro same;have numeric := congrArg BitVec.toNat same;rw [point,target] at numeric;omega
  have apartNext : physical (before.segments .ds) 0xfffe+1 ≠ physical (before.segments .es) (before.regs .di) := by
    intro same;have numeric := congrArg BitVec.toNat same;rw [next,target] at numeric;omega
  change read16 (getTokenStore before).memory (physical (before.segments .ds) 0xfffe) = _
  unfold loadWord read16
  rw [get_token_store_byte_frame apart,get_token_store_byte_frame apartNext]

/-- Every live label20 state constructs the actual four/nine-step BIOS prefix
to label21, with zero/one token byte appended, original resources/queue/SP,
and the live buffer word. The explicit scratch bound protects DS:FFFE from
STOSB; preserving this word does not follow from heap separation alone. -/
theorem fullCompile_getToken_scanner_bios {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65534)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat)
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat) :
    ∃ next out count, lookupLabel image.labels 21 = .ok next ∧
      SectorLisp.X86.BiosExecution count before out world world [] ∧
      count = (if (readByteReg before .dl).toNat ≤ 32 then 4 else 9) ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = BitVec.ofNat 16 next ∧
      TokenPrefixRep out scratch (if (readByteReg before .dl).toNat ≤ 32 then token else token++[readByteReg before .dl]) ∧
      out.regs .di = before.regs .di+(if (readByteReg before .dl).toNat ≤ 32 then 0 else 1) ∧
      out.regs .sp = before.regs .sp ∧ loadWord out .ds 0xfffe = loadWord before .ds 0xfffe ∧
      (∀ offset : Word, offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset) := by
  obtain ⟨next,ready,nextFound,_,look,readyPre,readyQueue,ip,character,readyToken,di,sp,_,memory,segments⟩ :=
    fullCompile_getToken_look_bios compiled pre keyboard found entry tokenRep
  by_cases space : (readByteReg before .dl).toNat ≤ 32
  · refine ⟨next,ready,4,nextFound,look,by simp [space],readyPre,readyQueue,?_,?_,?_,sp,?_,?_⟩
    · simpa [space] using ip
    · simpa [space] using readyToken
    · simpa [space] using di
    · simp only [loadWord,memory,segments]
    · intro offset bound;simp only [loadWord,memory,segments]
  · have readyIp : ready.ip = BitVec.ofNat 16 (target+12) := by simpa [space] using ip
    have readySafe : (ready.regs .di).toNat ≤ (loadWord ready .ds 0xfffe).toNat := by
      rw [di];simpa only [loadWord,memory,segments] using safe
    have nonzero : readByteReg ready .al ≠ 0 := by
      rw [character];intro zero;rw [zero] at space;exact space (by decide)
    have readyScratch : 32768+4*semantic.eval.data.next ≤ (ready.regs .di).toNat := by rw [di];exact heapScratch
    obtain ⟨_,store,storePre,storeQueue,stored,actualNext,storeIp,storeDi,_,_,storeSp,caller⟩ :=
      fullCompile_getToken_buffer_bios compiled readyPre readyQueue found readyIp readySafe readyToken
        (di.trans destination) (by omega) nonzero readyScratch
    let guarded := nativeGetTokenBufferStoreReady ready
    let out := nativeGetTokenExchange (getTokenStore guarded)
    have same : target+26 = next := by rw [nextFound] at actualNext;exact (Except.ok.inj actualNext).symm
    have bufferGuard := fullCompile_getToken_buffer_guard_runtime compiled readyPre readyQueue found readyIp readySafe
    have guardMemory : guarded.memory = ready.memory := bufferGuard.2.2.2.2.1
    have guardSegments : guarded.segments = ready.segments := bufferGuard.2.2.2.2.2.1
    have guardRegs : guarded.regs = ready.regs := bufferGuard.2.2.2.2.2.2
    have ds : guarded.segments .ds = 0x7c0 :=
      (congrFun guardSegments .ds).trans readyPre.representation.runtime.evaluation.heap.ds
    have es : guarded.segments .es = 0x7c0 := by
      rw [guardSegments,readyPre.extraSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
    have below : (guarded.regs .di).toNat < 65534 := by
      rw [guardRegs,di,destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show scratch+token.length < 65536 by omega)]
      omega
    have buffer : loadWord out .ds 0xfffe = loadWord before .ds 0xfffe := by
      change loadWord (getTokenStore guarded) .ds 0xfffe = _
      rw [store_buffer_word ds es below]
      simp only [loadWord,guardMemory,guardSegments,memory,segments]
    refine ⟨next,out,9,nextFound,by simpa using bios_execution_append look store,by simp [space],storePre,storeQueue,
      ?_,?_,?_,storeSp.trans sp,buffer,?_⟩
    · simpa [same] using storeIp
    · simpa [space,character] using stored
    · simpa [space,di] using storeDi
    · intro offset bound
      exact (caller offset bound).trans (by simp only [loadWord,memory,segments])
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_scanner_bios
