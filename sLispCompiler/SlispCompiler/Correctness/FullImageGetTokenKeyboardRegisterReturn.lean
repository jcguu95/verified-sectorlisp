import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueProtectedReturn
import SlispCompiler.Correctness.FullImageEchoRegisterReturn
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual all-key return retains caller RAM, queue, resources and AX/BP/DL roles.
Aided by Muse Spark and Codex. -/
private theorem native_cache_call_segments (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).segments = machine.segments := rfl

private theorem word_sub_add_two (value : Word) : value-2+2=value := by bv_decide

private theorem native_cache_call_di (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).regs .di = machine.regs .di := rfl
private theorem keyboard_clear_di (machine : State) :
    (fullImageGetTokenKeyboardCleared machine).regs .di = machine.regs .di := rfl

private theorem native_cache_call_register (machine : State) (target : Nat) (reg : Reg)
    (notBp : reg ≠ .bp) (notSp : reg ≠ .sp) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).regs reg = machine.regs reg := by
  cases reg <;> first | contradiction | rfl
private theorem keyboard_clear_register (machine : State) (reg : Reg) (notAx : reg ≠ .ax) :
    (fullImageGetTokenKeyboardCleared machine).regs reg = machine.regs reg := by
  cases reg <;> first | contradiction | rfl

/-- Every available key constructs the real compiler label21 keyboard/echo
return. The SAME endpoint has full source cache, heap, symbol/spare and code
resources with the ORIGINAL reserve, using only initial queue/stub premises. -/
theorem fullCompile_getToken_keyboard_queue_register_return {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {world : BiosWorld} {limit reserve : Nat}
    {target : Nat} {cursor : Word} {key : BiosKey} {remaining : List BiosKey}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 12 ≤ reserve)
    (found : lookupLabel image.labels 21 = .ok target) (entry : before.ip = BitVec.ofNat 16 target)
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (keys : FullImageKeyboardQueueRep before world cursor) (available : world.keys = key :: remaining)
    (teletype : FullImageTeletypeStubLoaded before) :
    ∃ count returned requests,
      SectorLisp.X86.BiosExecution count before returned world
        {world with keys := remaining, teletype := world.teletype++requests}
        (.keyboard key :: requests.map BiosEvent.teletype) ∧
      FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) returned limit reserve ∧
      requests.map TeletypeRequest.character = (if key.ascii = BitVec.ofNat 8 13 then [13,10] else [key.ascii]) ∧
      count = (if key.ascii = BitVec.ofNat 8 13 then 28 else 22) ∧
      returned.ip = BitVec.ofNat 16 (target+9) ∧ returned.regs .sp = before.regs .sp ∧
      FullImageKeyboardEnvironment returned
        {world with keys := remaining, teletype := world.teletype++requests} (cursor+2) ∧
      returned.regs .ax = before.regs .dx ∧ returned.regs .bp = key.word ∧
      readByteReg returned .dl = normalizeEchoByte key.ascii ∧
      FullImageKeyboardMemoryFrame before returned ∧ returned.regs .di = before.regs .di ∧
      (∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .bp → reg ≠ .sp → returned.regs reg = before.regs reg) := by
  let flagsImage := encodeFlags (fullImageGetTokenKeyboardCleared before).flags
  have valid : FlagsImage (fullImageGetTokenKeyboardCleared before).flags flagsImage := flags_encode_decode _
  let returned := fullImageKeyboardQueueReturned (fullImageGetTokenKeyboardCleared before) flagsImage
  let called := fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached returned) target 149
  have keyboard := fullCompile_getToken_keyboard_queue_entry compiled pre covered found entry valid loaded vector keys available teletype
  have caller := fullCompile_getToken_keyboard_queue_caller compiled pre covered found entry valid loaded vector keys available teletype
  have callerCommon := fullCompile_getToken_keyboard_queue_caller_common compiled pre covered found entry valid loaded vector keys available teletype
  have callerEnvironment := fullCompile_getToken_keyboard_queue_caller_environment compiled pre covered found entry valid loaded vector keys available teletype
  have callerMemory := fullCompile_getToken_keyboard_queue_caller_memory compiled pre covered found entry valid loaded vector keys available teletype
  have current : FullImageExecutionPre image semantic returned limit reserve := keyboard.2.2.1
  have native := fullCompile_getToken_native_cache_call compiled current.nativeCode current.codeSegment found keyboard.2.2.2.2.2.2.1
  have lower := current.room.lower
  have upper := current.room.upper
  have sp : (called.regs .sp).toNat = (returned.regs .sp).toNat-2 := by
    rw [native.2.2.1]; exact word_decrement_toNat _ 2 (by omega)
  have callUpper : (called.regs .sp).toNat+3 < 32768 := by rw [sp]; omega
  have callerPost : FullImageGetTokenKeyboardCallerPost image before called world {world with keys := remaining} key target 15 := caller.1
  have reserveEq : reserve-2+2=reserve := by omega
  have decoded := fullCompile_getToken_keyboard_queue_decode compiled pre.nativeCode pre.codeSegment found entry
  have clearPre := fullImage_getToken_keyboard_clear_pre pre
  have clearSs : (fullImageGetTokenKeyboardCleared before).segments .ss = 0x7c0 := by
    rw [clearPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have clearLower := clearPre.room.lower
  have keyboardLayout : InterruptLayout (fullImageGetTokenKeyboardCleared before) := ⟨clearSs, by omega, clearPre.room.upper⟩
  have control := fullImage_keyboard_queue_control_return decoded valid loaded vector keys keyboardLayout available
    (fullImage_getToken_keyboard_clear_function before)
  have returnedSp : returned.regs .sp = before.regs .sp := control.2.2.2.1
  have calledStack : (called.regs .sp).toNat = (before.regs .sp).toNat-2 := by rw [sp, returnedSp]
  have beforeLower : 12 ≤ (before.regs .sp).toNat := by have lower := pre.room.lower; omega
  have abi := fullImage_keyboard_queue_call_abi decoded valid loaded vector keys keyboardLayout available
    (fullImage_getToken_keyboard_clear_function before) clearPre.bx
  have calledDi : called.regs .di = before.regs .di :=
    (native_cache_call_di returned target).trans ((abi.1 .di (by decide)).trans (keyboard_clear_di before))
  have calledRegisters : ∀ reg, reg ≠ .ax → reg ≠ .bp → reg ≠ .sp → called.regs reg = before.regs reg := by
    intro reg notAx notBp notSp
    exact (native_cache_call_register returned target reg notBp notSp).trans
      ((abi.1 reg notAx).trans (keyboard_clear_register before reg notAx))
  by_cases cr : key.ascii = BitVec.ofNat 8 13
  · have calledCr : readByteReg called .al = 13 := callerPost.character.trans cr
    obtain ⟨out, first, second, after, echo, common, firstCr, secondLf, ip, stack, afterEq, returnedEnvironment, ax, bp, lookahead, echoMemory, echoRegisters⟩ :=
      fullCompile_raw149_stub_crlf_registers compiled callerCommon (by omega) callerPost.entry callUpper callerEnvironment.1 calledCr false
    have common' : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit reserve := by
      simpa only [reserveEq] using common
    refine ⟨28, out, [first,second], ?_, common', ?_, by simp [cr], ip.trans callerPost.returnWord, ?_, ?_, ax.trans callerEnvironment.2.1, bp.trans callerEnvironment.2.2, lookahead.trans (congrArg normalizeEchoByte callerPost.character), callerMemory.echo echoMemory calledStack beforeLower, (echoRegisters .di (by decide) (by decide) (by decide)).trans calledDi, ?_⟩
    · simpa [afterEq] using bios_execution_append callerPost.run echo
    · simp [cr, firstCr, secondLf]
    · rw [stack, native.2.2.1, returnedSp]; exact word_sub_add_two _
    · simpa [afterEq] using returnedEnvironment
    · intro reg notAx notDx notBp notSp
      exact (echoRegisters reg notAx notDx notSp).trans (calledRegisters reg notAx notBp notSp)
  · have calledNotCr : readByteReg called .al ≠ 13 := by rw [callerPost.character]; exact cr
    obtain ⟨out, request, after, echo, common, character, ip, stack, afterEq, returnedEnvironment, ax, bp, lookahead, echoMemory, echoRegisters⟩ :=
      fullCompile_raw149_stub_nonCr_registers compiled callerCommon (by omega) callerPost.entry callUpper callerEnvironment.1 calledNotCr
    have common' : FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic key.word) out limit reserve := by
      simpa only [reserveEq] using common
    refine ⟨22, out, [request], ?_, common', ?_, by simp [cr], ip.trans callerPost.returnWord, ?_, ?_, ax.trans callerEnvironment.2.1, bp.trans callerEnvironment.2.2, lookahead.trans (congrArg normalizeEchoByte callerPost.character), callerMemory.echo echoMemory calledStack beforeLower, (echoRegisters .di (by decide) (by decide) (by decide)).trans calledDi, ?_⟩
    · simpa [afterEq] using bios_execution_append callerPost.run echo
    · simp [cr, character.trans callerPost.character]
    · rw [stack, native.2.2.1, returnedSp]; exact word_sub_add_two _
    · simpa [afterEq] using returnedEnvironment
    · intro reg notAx notDx notBp notSp
      exact (echoRegisters reg notAx notDx notSp).trans (calledRegisters reg notAx notBp notSp)
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_register_return
