import SlispCompiler.Correctness.FullImageRawEchoRequests
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Native keyboard and echo derive full page/color requests from BX=2.
   Aided by Muse Spark and Codex. -/
private theorem word_sub_two_add_two (value : Word) : value-2+2=value :=
  BitVec.sub_add_cancel value 2

private theorem native_cache_call_bx (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).regs .bx=machine.regs .bx := by
  simp [fullImageGetTokenRawCalled,fullImageGetTokenKeyboardCached,
    nativeGetTokenRawCallInstruction,nativeGetTokenCacheInstruction,
    RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute,
    readOperand,writeOperand,setIp,setReg,storeWord,setMemory]

private theorem video_registers {machine : State} (bx : machine.regs .bx=BitVec.ofNat 16 2) :
    readByteReg machine .bh=0 ∧ readByteReg machine .bl=2 := by
  simp only [readByteReg,byteRegWord,byteRegHigh,bx]
  constructor <;> rfl

private theorem native_cache_call_segments (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).segments = machine.segments := rfl

/-- Label21, the real RAM queue handler, native MOV/CALL and the declared
INT10 stub construct a twenty-two-step non-CR echo/return. Every world change
and the return address come from the actual machine path. -/
theorem fullCompile_getToken_keyboard_queue_nonCr_requests {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) (notCr : key.ascii ≠ 13) :
    ∃ returned request,
      SectorLisp.X86.BiosExecution 22 before returned world
        {world with keys := remaining, teletype := world.teletype++[request]}
        [.keyboard key, .teletype request] ∧ request.character = key.ascii ∧
      returned.ip = BitVec.ofNat 16 (target+9) ∧ returned.regs .sp = before.regs .sp ∧
      request = ⟨key.ascii,0,2⟩ := by
  let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
  let called := fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached returned) target 149
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  have caller := fullCompile_getToken_keyboard_queue_caller compiled pre covered found entry valid loaded vector keys available teletype
  have current : FullImageExecutionPre image semantic returned limit reserve := keyboard.2.2.1
  have native := fullCompile_getToken_native_cache_call compiled current.nativeCode current.codeSegment found keyboard.2.2.2.2.2.2.1
  have lower := current.room.lower
  have upper := current.room.upper
  have sp : (called.regs .sp).toNat = (returned.regs .sp).toNat-2 := by
    rw [native.2.2.1]; exact word_decrement_toNat _ 2 (by omega)
  have ss : called.segments .ss = 0x7c0 := by
    rw [native_cache_call_segments]
    rw [current.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout called := ⟨ss, by rw [sp]; omega, by rw [sp]; omega⟩
  have callerPost : FullImageGetTokenKeyboardCallerPost image before called world {world with keys := remaining} key target 15 := caller.1
  have calledNotCr : readByteReg called .al ≠ 13 := by rw [callerPost.character]; exact notCr
  obtain ⟨out, request, after, echo, character, ip, stack, afterEq, requestEq⟩ :=
    fullCompile_raw149_stub_nonCr_requests compiled callerPost.runtime callerPost.cs callerPost.entry layout caller.2 calledNotCr
  have whole := bios_execution_append callerPost.run echo
  have actual : SectorLisp.X86.BiosExecution 22 before out world after [.keyboard key, .teletype request] := by
    simpa using whole
  have decoded := fullCompile_getToken_keyboard_queue_decode compiled pre.nativeCode pre.codeSegment found entry
  have clearPre := fullImage_getToken_keyboard_clear_pre pre
  have clearSs : (fullImageGetTokenKeyboardCleared before).segments .ss = 0x7c0 := by
    rw [clearPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have clearLower := clearPre.room.lower
  have keyboardLayout : InterruptLayout (fullImageGetTokenKeyboardCleared before) :=
    ⟨clearSs, by omega, clearPre.room.upper⟩
  have control := fullImage_keyboard_queue_control_return decoded valid loaded vector keys keyboardLayout available
    (fullImage_getToken_keyboard_clear_function before)
  have returnedSp : returned.regs .sp = before.regs .sp := control.2.2.2.1
  refine ⟨out, request, ?_, character.trans callerPost.character, ip.trans callerPost.returnWord, ?_, ?_⟩
  · simpa [afterEq] using actual
  · rw [stack, native.2.2.1, returnedSp]
    exact word_sub_two_add_two _
  · have bx : called.regs .bx=BitVec.ofNat 16 2 :=
      (native_cache_call_bx returned target).trans current.bx
    obtain ⟨page,color⟩ := video_registers bx
    rw [requestEq]
    simp only [teletypeRequest,callerPost.character,page,color]

/-- Compiler label21 and the initial RAM queue/IRET stub construct the
entire twenty-eight-step CR/LF echo and return with original SP restored. -/
theorem fullCompile_getToken_keyboard_queue_crlf_requests {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey} {flagsImage : Word}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) (cr : key.ascii = 13) (auxiliary : Bool) :
    ∃ returned first second,
      SectorLisp.X86.BiosExecution 28 before returned world
        {world with keys := remaining, teletype := world.teletype++[first, second]}
        [.keyboard key, .teletype first, .teletype second] ∧ first.character = 13 ∧ second.character = 10 ∧
      returned.ip = BitVec.ofNat 16 (target+9) ∧ returned.regs .sp = before.regs .sp ∧
      first=⟨13,0,2⟩ ∧ second=⟨10,0,2⟩ := by
  let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
  let called := fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached returned) target 149
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  have caller := fullCompile_getToken_keyboard_queue_caller compiled pre covered found entry valid loaded vector keys available teletype
  have current : FullImageExecutionPre image semantic returned limit reserve := keyboard.2.2.1
  have native := fullCompile_getToken_native_cache_call compiled current.nativeCode current.codeSegment found keyboard.2.2.2.2.2.2.1
  have lower := current.room.lower
  have upper := current.room.upper
  have sp : (called.regs .sp).toNat = (returned.regs .sp).toNat-2 := by
    rw [native.2.2.1]; exact word_decrement_toNat _ 2 (by omega)
  have ss : called.segments .ss = 0x7c0 := by
    rw [native_cache_call_segments]
    rw [current.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout called := ⟨ss, by rw [sp]; omega, by rw [sp]; omega⟩
  have callerPost : FullImageGetTokenKeyboardCallerPost image before called world {world with keys := remaining} key target 15 := caller.1
  have calledCr : readByteReg called .al = 13 := callerPost.character.trans cr
  obtain ⟨out, first, second, after, echo, firstCr, secondLf, ip, stack, afterEq, firstEq, secondEq⟩ :=
    fullCompile_raw149_stub_crlf_requests compiled callerPost.runtime callerPost.cs callerPost.entry layout caller.2 calledCr auxiliary
  have whole := bios_execution_append callerPost.run echo
  have actual : SectorLisp.X86.BiosExecution 28 before out world after [.keyboard key, .teletype first, .teletype second] := by
    simpa using whole
  have decoded := fullCompile_getToken_keyboard_queue_decode compiled pre.nativeCode pre.codeSegment found entry
  have clearPre := fullImage_getToken_keyboard_clear_pre pre
  have clearSs : (fullImageGetTokenKeyboardCleared before).segments .ss = 0x7c0 := by
    rw [clearPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have clearLower := clearPre.room.lower
  have keyboardLayout : InterruptLayout (fullImageGetTokenKeyboardCleared before) :=
    ⟨clearSs, by omega, clearPre.room.upper⟩
  have control := fullImage_keyboard_queue_control_return decoded valid loaded vector keys keyboardLayout available
    (fullImage_getToken_keyboard_clear_function before)
  have returnedSp : returned.regs .sp = before.regs .sp := control.2.2.2.1
  refine ⟨out, first, second, ?_, firstCr, secondLf, ip.trans callerPost.returnWord, ?_, ?_, ?_⟩
  · simpa [afterEq] using actual
  · rw [stack, native.2.2.1, returnedSp]
    exact word_sub_two_add_two _
  · have bx : called.regs .bx=BitVec.ofNat 16 2 :=
      (native_cache_call_bx returned target).trans current.bx
    obtain ⟨page,color⟩ := video_registers bx
    rw [firstEq]
    simp only [teletypeRequest,calledCr,page,color]
  · have bx : called.regs .bx=BitVec.ofNat 16 2 :=
      (native_cache_call_bx returned target).trans current.bx
    obtain ⟨page,color⟩ := video_registers bx
    rw [secondEq,page,color]

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_nonCr_requests
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_crlf_requests
