import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueCaller
import SlispCompiler.Correctness.FullImageTeletypeStubExecution
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Construct echo from the initial IRET stub rather than assume successful
firmware histories. Aided by Muse Spark and Codex. -/

private theorem architecture_zero_eq {before out : State}
    (zero : ArchitectureCore.Steps 0 before out) : out = before := by
  cases zero; rfl

/-- Actual raw149 plus the declared IRET-only BIOS constructs the seven-step
non-CR echo and return, with the submitted character and world update. -/
theorem fullCompile_raw149_stub_nonCr_return {text : String} {image : Image}
    {called : State} {world : BiosWorld} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image called)
    (cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : called.ip = 149) (layout : InterruptLayout called)
    (stub : FullImageTeletypeStubLoaded called) (notCr : readByteReg called .al ≠ 13) :
    ∃ returned request after,
      SectorLisp.X86.BiosExecution 7 called returned world after [.teletype request] ∧
      request.character = readByteReg called .al ∧
      returned.ip = loadWord called .ss (called.regs .sp) ∧
      returned.regs .sp = called.regs .sp+2 ∧
      after = {world with teletype := world.teletype++[request]} := by
  let request := putCharRequestState called
  have frame := put_char_request_frame called
  have sp : request.regs .sp = called.regs .sp := frame.2.2.2.2.2 .sp (by decide)
  have segments : request.segments = called.segments := frame.2.2.2.1
  have requestLayout : InterruptLayout request := by
    refine ⟨(congrFun segments .ss).trans layout.ss, ?_, ?_⟩
    · rw [sp]; exact layout.lower
    · rw [sp]; exact layout.upper
  have loaded : FullImageTeletypeStubLoaded request := stub.memory_frame frame.2.2.1
  obtain ⟨witness, count, _, requestEq, afterEq⟩ :=
    fullImage_teletype_stub_witness world loaded requestLayout frame.1
  have zero : ArchitectureCore.Steps 0 (interruptData request 16 2 witness.image) witness.exited := by
    rw [← count]; exact witness.firmware
  have exited : witness.exited = interruptData request 16 2 witness.image := architecture_zero_eq zero
  have abi : FullImageTeletypeFirmwareFrame image request witness.exited witness.image := by
    refine ⟨witness.abi, ?_⟩
    intro offset bound
    rw [exited]; rfl
  have prefixRun := fullCompile_raw149_teletype_prefix compiled runtime cs entry layout layout.upper witness
  have character : readByteReg (iretData witness.exited) .al = readByteReg called .al :=
    put_char_trace_character prefixRun.2.2.2.1
  have afterNotCr : readByteReg (iretData witness.exited) .al ≠ 13 := by rw [character]; exact notCr
  have suffix := fullCompile_raw149_teletype_nonCr_return compiled runtime cs entry layout layout.upper witness abi afterNotCr
  refine ⟨putCharReturn (iretData witness.exited), witness.request, witness.after, ?_, ?_, suffix.2.2.2.1, suffix.2.2.2.2, ?_⟩
  · simpa [count] using suffix.2.1
  · rw [requestEq, frame.2.1]; rfl
  · rw [afterEq, ← requestEq]

private theorem native_cache_call_segments (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).segments = machine.segments := rfl

/-- Label21, the real RAM queue handler, native MOV/CALL and the declared
INT10 stub construct a twenty-two-step non-CR echo/return. Every world change
and the return address come from the actual machine path. -/
theorem fullCompile_getToken_keyboard_queue_nonCr_return {text : String} {image : Image}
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
      returned.ip = BitVec.ofNat 16 (target+9) ∧ returned.regs .sp = before.regs .sp := by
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
  obtain ⟨out, request, after, echo, character, ip, stack, afterEq⟩ :=
    fullCompile_raw149_stub_nonCr_return compiled callerPost.runtime callerPost.cs callerPost.entry layout caller.2 calledNotCr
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
  refine ⟨out, request, ?_, character.trans callerPost.character, ip.trans callerPost.returnWord, ?_⟩
  · simpa [afterEq] using actual
  · rw [stack, native.2.2.1, returnedSp]
    bv_decide
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_raw149_stub_nonCr_return
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_nonCr_return
