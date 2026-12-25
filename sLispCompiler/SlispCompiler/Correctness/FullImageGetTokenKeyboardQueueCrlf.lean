import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueEcho
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Both CR/LF services are constructed from the retained initial IRET stub.
Aided by Muse Spark and Codex. -/
private theorem architecture_zero_eq {before out : State}
    (zero : ArchitectureCore.Steps 0 before out) : out = before := by
  cases zero; rfl

/-- Initial stub bytes construct a full-image witness and preserve the stub
at its actual IRET return. No successful firmware path is supplied. -/
theorem fullImage_teletype_stub_full_witness {image : Image} {st : State} (world : BiosWorld)
    (loaded : FullImageTeletypeStubLoaded st) (layout : InterruptLayout st)
    (function : readByteReg st .ah=14) :
    ∃ witness : TeletypeFirmwareWitness st world,
      witness.firmwareCount=0 ∧
      FullImageTeletypeFirmwareFrame image st witness.exited witness.image ∧
      FullImageTeletypeStubLoaded (iretData witness.exited) ∧
      witness.request=teletypeRequest st ∧
      witness.after={world with teletype:=world.teletype++[witness.request]} := by
  obtain ⟨witness, count, _, request, after⟩ := fullImage_teletype_stub_witness world loaded layout function
  have zero : ArchitectureCore.Steps 0 (interruptData st 16 2 witness.image) witness.exited := by
    rw [← count]; exact witness.firmware
  have exited := architecture_zero_eq zero
  have frame : FullImageTeletypeFirmwareFrame image st witness.exited witness.image := by
    refine ⟨witness.abi, ?_⟩
    intro offset bound
    rw [exited]; rfl
  have retained : FullImageTeletypeStubLoaded (iretData witness.exited) := by
    rw [exited]
    exact (fullImage_teletype_stub_interrupt loaded layout 16 2 witness.image).memory_frame (by rfl)
  exact ⟨witness, count, frame, retained, request, by rw [after, request]⟩

private theorem fullImage_put_char_dispatch_frame (machine : State) :
    (putCharDispatch machine).memory=machine.memory ∧
    (putCharDispatch machine).segments=machine.segments ∧
    (putCharDispatch machine).regs=machine.regs := by
  have compareMemory : (putCharCompare machine).memory=machine.memory := by
    change (byteAluData _ .cmp .al _).memory=machine.memory
    rw [byteAlu_memory]
    rfl
  have compareSegments : (putCharCompare machine).segments=machine.segments := by
    change (byteAluData _ .cmp .al _).segments=machine.segments
    rw [byteAlu_segments]
    rfl
  have compareRegs : (putCharCompare machine).regs=machine.regs := by
    change (byteAluData _ .cmp .al _).regs=machine.regs
    rw [byte_cmp_registers]
    rfl
  by_cases taken : conditionHolds (putCharCompare machine).flags .equal=true
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]
  · simp [putCharDispatch,SectorLisp.X86.execute,setIp,taken,compareMemory,
      compareSegments,compareRegs]


/-- Raw149 executes two independently constructed stub services and returns
in thirteen steps with the exact CR/LF output and caller return word. -/
theorem fullCompile_raw149_stub_crlf_return {text : String} {image : Image}
    {called : State} {world : BiosWorld} (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image called)
    (cs : called.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : called.ip = 149) (layout : InterruptLayout called)
    (stub : FullImageTeletypeStubLoaded called) (cr : readByteReg called .al = 13)
    (auxiliary : Bool) :
    ∃ returned first second after,
      SectorLisp.X86.BiosExecution 13 called returned world after [.teletype first, .teletype second] ∧
      first.character = 13 ∧ second.character = 10 ∧
      returned.ip = loadWord called .ss (called.regs .sp) ∧
      returned.regs .sp = called.regs .sp+2 ∧
      after = {world with teletype := world.teletype++[first, second]} := by
  let request := putCharRequestState called
  have requestFrame := put_char_request_frame called
  have sp : request.regs .sp = called.regs .sp := requestFrame.2.2.2.2.2 .sp (by decide)
  have segments : request.segments = called.segments := requestFrame.2.2.2.1
  have requestLayout : InterruptLayout request := by
    refine ⟨(congrFun segments .ss).trans layout.ss, ?_, ?_⟩
    · rw [sp]; exact layout.lower
    · rw [sp]; exact layout.upper
  have loaded : FullImageTeletypeStubLoaded request := stub.memory_frame requestFrame.2.2.1
  obtain ⟨first, firstCount, firstFrame, firstStub, _, firstAfter⟩ :=
    fullImage_teletype_stub_full_witness (image := image) world loaded requestLayout requestFrame.1
  have prefixRun := fullCompile_raw149_teletype_prefix compiled runtime cs entry layout layout.upper first
  have post := prefixRun.2.2.2.1
  let afterBios := iretData first.exited
  have requestRuntime : RuntimePatchesLoaded image request := by
    intro offset byte member
    rw [requestFrame.2.2.1]; exact runtime offset byte member
  have firstRuntime : RuntimePatchesLoaded image afterBios :=
    requestRuntime.fullImage_teletype_iret compiled requestLayout firstFrame
  have firstCs : afterBios.segments .cs = BitVec.ofNat 16 image.executionSegment := by
    rw [post.segments, segments]; exact cs
  have firstCr : readByteReg afterBios .al = 13 := (put_char_trace_character post).trans cr
  have crLf := fullCompile_raw149_cr_to_lf compiled firstRuntime firstCs post.entry firstCr auxiliary (world := first.after)
  let lf := putLfState auxiliary (putCharDispatch afterBios)
  have lfSp : lf.regs .sp = called.regs .sp := crLf.2.2.2.2.2.1.trans (post.stack.trans sp)
  have lfSegments : lf.segments = called.segments := crLf.2.2.2.2.2.2.trans (post.segments.trans segments)
  have lfLayout : InterruptLayout lf := ⟨(congrFun lfSegments .ss).trans layout.ss,
    by rw [lfSp]; exact layout.lower, by rw [lfSp]; exact layout.upper⟩
  have lfMemory : lf.memory = afterBios.memory := by
    exact (put_lf_frame (putCharDispatch afterBios) auxiliary).1.trans (fullImage_put_char_dispatch_frame afterBios).1
  have lfStub : FullImageTeletypeStubLoaded lf := firstStub.memory_frame lfMemory
  let secondRequest := putCharRequestState lf
  have secondRequestFrame := put_char_request_frame lf
  have secondSp : secondRequest.regs .sp = lf.regs .sp := secondRequestFrame.2.2.2.2.2 .sp (by decide)
  have secondSegments : secondRequest.segments = lf.segments := secondRequestFrame.2.2.2.1
  have secondLayout : InterruptLayout secondRequest := by
    refine ⟨(congrFun secondSegments .ss).trans lfLayout.ss, ?_, ?_⟩
    · rw [secondSp]; exact lfLayout.lower
    · rw [secondSp]; exact lfLayout.upper
  have secondStub : FullImageTeletypeStubLoaded secondRequest := lfStub.memory_frame secondRequestFrame.2.2.1
  obtain ⟨second, secondCount, secondFrame, _, _, secondAfter⟩ :=
    fullImage_teletype_stub_full_witness (image := image) first.after secondStub secondLayout secondRequestFrame.1
  have whole := fullCompile_raw149_teletype_crlf_return compiled runtime cs entry layout layout.upper cr auxiliary
    first firstFrame second secondFrame
  refine ⟨putCharReturn (iretData second.exited), first.request, second.request, second.after,
    ?_, whole.2.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2.1, whole.2.2.2.2.2.2, ?_⟩
  · simpa [firstCount, secondCount] using whole.2.1
  · rw [secondAfter]
    have update := congrArg
      (fun value : BiosWorld => {value with teletype := value.teletype++[second.request]}) firstAfter
    change ({keys := first.after.keys, teletype := first.after.teletype++[second.request]} : BiosWorld) =
      ({keys := world.keys, teletype := (world.teletype++[first.request])++[second.request]} : BiosWorld) at update
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using update

private theorem native_cache_call_segments (machine : State) (target : Nat) :
    (fullImageGetTokenRawCalled (fullImageGetTokenKeyboardCached machine) target 149).segments = machine.segments := rfl

/-- Compiler label21 and the initial RAM queue/IRET stub construct the
entire twenty-eight-step CR/LF echo and return with original SP restored. -/
theorem fullCompile_getToken_keyboard_queue_crlf_return {text : String} {image : Image}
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
  have calledCr : readByteReg called .al = 13 := callerPost.character.trans cr
  obtain ⟨out, first, second, after, echo, firstCr, secondLf, ip, stack, afterEq⟩ :=
    fullCompile_raw149_stub_crlf_return compiled callerPost.runtime callerPost.cs callerPost.entry layout caller.2 calledCr auxiliary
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
  refine ⟨out, first, second, ?_, firstCr, secondLf, ip.trans callerPost.returnWord, ?_⟩
  · simpa [afterEq] using actual
  · rw [stack, native.2.2.1, returnedSp]
    bv_decide
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_teletype_stub_full_witness
#print axioms SlispCompiler.Correctness.fullCompile_raw149_stub_crlf_return
#print axioms SlispCompiler.Correctness.fullCompile_getToken_keyboard_queue_crlf_return
