import SlispCompiler.Correctness.FullImageGetTokenNativeBoundary
import SlispCompiler.Correctness.FullImageReadCallEntry
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Actual native8 CALL9/finite source child/return8+15.
Aided by Muse Spark and Codex. -/
private theorem word_sub_add_two (value : Word) : value-2+2=value := by bv_decide
/-- Independent current caller/input/resource bounds construct the complete
actual native8 CALL9, source scanner and NUL/RET. The same returned state has
native8+15, restored original SP/reserve and full source/cache/input/echo
observations. No successful child execution or recursive list result is given. -/
theorem fullCompile_read_call_token_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {machine : State} {limit reserve target : Nat} {world : BiosWorld} {cursor : Word} {keys : List BiosKey} {result : TokenScanResult}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic machine limit reserve)
    (keyboard : FullImageKeyboardEnvironment machine world cursor) (covered : 14≤reserve)
    (found8 : lookupLabel image.labels 8=.ok target) (entry8 : machine.ip=BitVec.ofNat 16 (target+12))
    (stackSafe : (loadWord machine .ds 0xfffc).toNat+2 ≤ (machine.regs .sp).toNat)
    (scratchRoom : 32768+4*semantic.eval.data.next+keys.length+2 < 65534)
    (bufferRoom : 32768+4*semantic.eval.data.next+keys.length+1 ≤ (loadWord machine .ds 0xfffe).toNat)
    (input : world.keys=keys) (observed : scanToken (readByteReg machine .dl) [] keys=some result) :
    ∃ out count after events requests finalCursor, SectorLisp.X86.BiosExecution count machine out world after events ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit reserve ∧
      FullImageKeyboardEnvironment out after finalCursor ∧ ScratchTokenRep out (32768+4*semantic.eval.data.next) result.token ∧
      out.ip = BitVec.ofNat 16 (target+15) ∧ out.regs .sp = machine.regs .sp ∧ readByteReg out .dl = result.pending ∧ out.regs .bp = result.cache.word ∧
      after.keys = result.remaining ∧ after.teletype = world.teletype++requests ∧
      0<result.token.length ∧ keys[result.consumed-1]? = some result.cache ∧
      1≤result.consumed ∧ result.consumed≤keys.length ∧ result.remaining=keys.drop result.consumed ∧
      finalCursor = cursor+BitVec.ofNat 16 (2*result.consumed) ∧
      fullImageKeyboardEvents events = keys.take result.consumed ∧
      fullImageTeletypeCharacters events = requests.map TeletypeRequest.character ∧
      requests.map TeletypeRequest.character = (keys.take result.consumed).flatMap fullImageKeyEchoCharacters ∧
      (∃ front, result.token=front++[readByteReg out .al]) ∧
      (readByteReg out .al=40 ↔ result.token=[40]) ∧ loadWord out .ds 0xfffc=loadWord machine .ds 0xfffc := by
  obtain ⟨callee,found9,_,call,callPre,callQueue,callIp,callSp,callWord,callRegs,callSegments,_,callWords,callBoundary⟩ :=
    fullCompile_read_native_call compiled pre keyboard (by omega) found8 entry8
  let called := fullImageReadCalled machine target callee
  have originalLower : 2≤(machine.regs .sp).toNat := by have lower := pre.room.lower;omega
  have calledNat : (called.regs .sp).toNat=(machine.regs .sp).toNat-2 := by
    rw [callSp];exact word_decrement_toNat _ 2 originalLower
  have returnRoom : (called.regs .sp).toNat+3<32768 := by rw [calledNat];have upper := pre.room.upper;omega
  have childSafe : (loadWord called .ds 0xfffc).toNat≤(called.regs .sp).toNat := by
    rw [callBoundary,calledNat];omega
  have ss : machine.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : machine.segments .ds=0x7c0 := by
    rw [pre.dataSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have calledDs : called.segments .ds=0x7c0 := (congrFun callSegments .ds).trans ds
  have calledSs : called.segments .ss=0x7c0 := (congrFun callSegments .ss).trans ss
  have bufferWord : loadWord called .ss 0xfffe=loadWord machine .ss 0xfffe := callWords (0xfffe : Word) (by decide)
    (by have upper := pre.room.upper;change (machine.regs .sp).toNat≤65534;omega)
  have buffer : loadWord called .ds 0xfffe=loadWord machine .ds 0xfffe := by
    simpa only [loadWord,calledDs,calledSs,ds,ss] using bufferWord
  have childBufferRoom : 32768+4*semantic.eval.data.next+keys.length+1≤(loadWord called .ds 0xfffe).toNat := by
    rw [buffer];exact bufferRoom
  have calledDx : called.regs .dx=machine.regs .dx := callRegs .dx (by decide)
  have pending : readByteReg called .dl=readByteReg machine .dl := by
    simp only [readByteReg,byteRegWord,byteRegHigh,calledDx]
  have childObserved : scanToken (readByteReg called .dl) [] keys=some result := by rw [pending];exact observed
  obtain ⟨out,count,after,events,requests,finalCursor,run,outPre,outQueue,outToken,ip,sp,dl,bp,remaining,teletype,
    nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,outSaved,classify,outBoundary⟩ :=
    fullCompile_getToken_native_boundary compiled callPre callQueue (by omega) found9 callIp returnRoom childSafe
      scratchRoom childBufferRoom input childObserved
  have charged : reserve-2+2=reserve := by omega
  have returnedPre : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic result.cache.word) out limit reserve := by
    simpa only [charged] using outPre
  have returnedSp : out.regs .sp=machine.regs .sp := by rw [sp,callSp];exact word_sub_add_two _
  exact ⟨out,1+count,after,events,requests,finalCursor,
    by simpa using bios_execution_append call run,returnedPre,outQueue,outToken,ip.trans callWord,returnedSp,
    dl,bp,remaining,teletype,nonempty,lastKey,positive,bounded,suffix,cursorEq,keyEvents,charEvents,echo,outSaved,classify,
    outBoundary.trans callBoundary⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_call_token_return
