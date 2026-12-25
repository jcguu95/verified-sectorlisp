import SlispCompiler.Correctness.FullImageGetTokenScannerBios
import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual STOSB/XCHG saves the appended character in low SI.
Aided by Muse Spark and Codex. -/
private theorem runtime_append {n m : Nat} {before middle out : State}
    (first : RuntimeCore.Steps n before middle) (last : RuntimeCore.Steps m middle out) :
    RuntimeCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa using last
  | succ step rest ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using RuntimeCore.Steps.succ step (ih last)

/-- The four actual MOV/CMP/JBE/E9 instructions construct a BIOS CPU trace
at the same full-resource/token/queue endpoint, preserving live RAM/SP/SI. -/
private theorem look_pending {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token) :
    ∃ next out, lookupLabel image.labels 21 = .ok next ∧ RuntimeCore.Steps 4 before out ∧
      SectorLisp.X86.BiosExecution 4 before out world world [] ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = (if (readByteReg before .dl).toNat ≤ 32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+12)) ∧
      readByteReg out .al = readByteReg before .dl ∧ TokenPrefixRep out scratch token ∧
      out.regs .di = before.regs .di ∧ out.regs .sp = before.regs .sp ∧ out.regs .si = before.regs .si ∧ out.regs .dx = before.regs .dx ∧
      out.memory = before.memory ∧ out.segments = before.segments := by
  obtain ⟨actual,next,actualFound,nextFound,base,_,whole⟩ := fullCompile_getToken_look_bytes compiled
  have same : actual = target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  obtain ⟨look,lookPre,lookQueue,lookIp,character,below,lookMemory,di⟩ :=
    fullCompile_getToken_look_compare_runtime compiled pre keyboard found entry
  let compared := getTokenLoopSpace before
  have branchWindow := congrArg (fun bytes : List Byte => (bytes.drop 4).take 8) whole
  have relative : target+4-image.layout.codeStart = target-image.layout.codeStart+4 := by omega
  have bound : target+4+8 ≤ 65536 := by have h := fullCompile_getToken_look_bound compiled found;omega
  obtain ⟨out,branch,_,outPre,outQueue,ip,memory,segments,regs,_⟩ :=
    fullImage_native_branch_trampoline (site := target+4) (next := next) (opcode := 0x76) (condition := .belowOrEqual)
      compiled lookPre lookQueue (by omega) bound
      (by simpa [List.drop_take,List.take_take,List.drop_drop,relative,List.map_append,relativeBytes,wordBytes,Nat.add_assoc] using branchWindow)
      lookIp (by decide) (by intro tail;rfl)
  have run : RuntimeCore.Steps 4 before out := runtime_append look branch
  have finalMemory := memory.trans lookMemory
  have finalSegments : out.segments = before.segments := segments
  have token : TokenPrefixRep out scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside
    rw [finalMemory,finalSegments]
    exact tokenRep.bytes i inside
  have preserved : ∀ reg, reg ≠ .ax → compared.regs reg = before.regs reg := by
    intro reg apart
    exact writeByteReg_other_word before .al _ reg apart
  refine ⟨next,out,nextFound,run,bios_execution_base_steps run world,outPre,outQueue,?_,?_,token,
    (congrFun regs .di).trans di,(congrFun regs .sp).trans (preserved .sp (by decide)),
    (congrFun regs .si).trans (preserved .si (by decide)),(congrFun regs .dx).trans (preserved .dx (by decide)),finalMemory,finalSegments⟩
  · rw [below] at ip
    simpa [Nat.add_assoc] using ip
  · simpa only [readByteReg,regs] using character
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
theorem fullCompile_getToken_scanner_boundary {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve target scratch : Nat}
    {world : BiosWorld} {cursor : Word} {token : List Byte}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic before limit reserve)
    (keyboard : FullImageKeyboardEnvironment before world cursor)
    (found : lookupLabel image.labels 20 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (tokenRep : TokenPrefixRep before scratch token)
    (destination : before.regs .di = BitVec.ofNat 16 (scratch+token.length))
    (room : scratch+token.length+1 < 65532)
    (heapScratch : 32768+4*semantic.eval.data.next ≤ (before.regs .di).toNat)
    (safe : (before.regs .di).toNat ≤ (loadWord before .ds 0xfffe).toNat) :
    ∃ next out count, lookupLabel image.labels 21 = .ok next ∧
      SectorLisp.X86.BiosExecution count before out world world [] ∧
      count = (if (readByteReg before .dl).toNat ≤ 32 then 4 else 9) ∧
      FullImageExecutionPre image semantic out limit reserve ∧ FullImageKeyboardEnvironment out world cursor ∧
      out.ip = BitVec.ofNat 16 next ∧
      TokenPrefixRep out scratch (if (readByteReg before .dl).toNat ≤ 32 then token else token++[readByteReg before .dl]) ∧
      out.regs .di = before.regs .di+(if (readByteReg before .dl).toNat ≤ 32 then 0 else 1) ∧
      out.regs .sp = before.regs .sp ∧ readByteReg out .dl = readByteReg before .dl ∧ loadWord out .ds 0xfffe = loadWord before .ds 0xfffe ∧
      (∀ offset : Word, offset.toNat+1 < 32768 → loadWord out .ss offset = loadWord before .ss offset) ∧
      (32 < (readByteReg before .dl).toNat → BitVec.ofNat 8 (out.regs .si).toNat = readByteReg before .dl) ∧
      loadWord out .ds 0xfffc = loadWord before .ds 0xfffc := by
  obtain ⟨next,ready,nextFound,_,look,readyPre,readyQueue,ip,character,readyToken,di,sp,si,dx,memory,segments⟩ :=
    look_pending compiled pre keyboard found entry tokenRep
  by_cases space : (readByteReg before .dl).toNat ≤ 32
  · refine ⟨next,ready,4,nextFound,look,by simp [space],readyPre,readyQueue,?_,?_,?_,sp,?_,?_,?_,?_,?_⟩
    · simpa [space] using ip
    · simpa [space] using readyToken
    · simpa [space] using di
    · simpa [readByteReg,byteRegWord,byteRegHigh] using congrArg (fun word : Word => BitVec.ofNat 8 word.toNat) dx
    · simp only [loadWord,memory,segments]
    · intro offset bound;simp only [loadWord,memory,segments]
    · intro nonspace;omega
    · simp only [loadWord,memory,segments]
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
    have finalDx : out.regs .dx = before.regs .dx :=
      (show out.regs .dx = guarded.regs .dx from rfl).trans ((congrFun guardRegs .dx).trans dx)
    have finalDl : readByteReg out .dl = readByteReg before .dl := by simpa [readByteReg,byteRegWord,byteRegHigh] using congrArg (fun word : Word => BitVec.ofNat 8 word.toNat) finalDx
    have boundary : loadWord out .ds 0xfffc = loadWord before .ds 0xfffc := by
      change loadWord (getTokenStore guarded) .ds 0xfffc = _
      have belowBoundary : (guarded.regs .di).toNat < (0xfffc : Word).toNat := by
        rw [guardRegs,di,destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show scratch+token.length < 65536 by omega)]
        change scratch+token.length < 65532
        omega
      rw [fullImage_token_store_upper_word ds es belowBoundary (by decide)]
      simp only [loadWord,guardMemory,guardSegments,memory,segments]
    refine ⟨next,out,9,nextFound,by simpa using bios_execution_append look store,by simp [space],storePre,storeQueue,
      ?_,?_,?_,storeSp.trans sp,finalDl,buffer,?_,?_,boundary⟩
    · simpa [same] using storeIp
    · simpa [space,character] using stored
    · simpa [space,di] using storeDi
    · intro offset bound
      exact (caller offset bound).trans (by simp only [loadWord,memory,segments])
    · intro nonspace
      have saved : out.regs .si = ready.regs .ax := by
        change guarded.regs .ax = ready.regs .ax
        exact congrFun guardRegs .ax
      rw [saved]
      simpa [readByteReg,byteRegWord,byteRegHigh] using character
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_scanner_boundary
