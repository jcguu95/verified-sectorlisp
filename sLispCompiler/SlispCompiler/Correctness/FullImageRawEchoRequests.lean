import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueCrlf
import SectorLisp.AssemblyRead
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Construct full requests from actual INT10 registers and the declared IRET stub.
   No legacy execution or desired request is a premise. Aided by Muse Spark and Codex. -/
private theorem architecture_zero_eq {before out : State}
    (zero : ArchitectureCore.Steps 0 before out) : out = before := by
  cases zero; rfl

/-- Actual raw149 plus the declared IRET-only BIOS constructs the seven-step
non-CR echo and return, with the submitted character and world update. -/
theorem fullCompile_raw149_stub_nonCr_requests {text : String} {image : Image}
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
      after = {world with teletype := world.teletype++[request]} ∧
      request = teletypeRequest called := by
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
  refine ⟨putCharReturn (iretData witness.exited), witness.request, witness.after, ?_, ?_, suffix.2.2.2.1, suffix.2.2.2.2, ?_, ?_⟩
  · simpa [count] using suffix.2.1
  · rw [requestEq, frame.2.1]; rfl
  · rw [afterEq, ← requestEq]

  · exact requestEq.trans frame.2.1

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
theorem fullCompile_raw149_stub_crlf_requests {text : String} {image : Image}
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
      after = {world with teletype := world.teletype++[first, second]} ∧
      first = teletypeRequest called ∧
      second = ⟨10,readByteReg called .bh,readByteReg called .bl⟩ := by
  let request := putCharRequestState called
  have requestFrame := put_char_request_frame called
  have sp : request.regs .sp = called.regs .sp := requestFrame.2.2.2.2.2 .sp (by decide)
  have segments : request.segments = called.segments := requestFrame.2.2.2.1
  have requestLayout : InterruptLayout request := by
    refine ⟨(congrFun segments .ss).trans layout.ss, ?_, ?_⟩
    · rw [sp]; exact layout.lower
    · rw [sp]; exact layout.upper
  have loaded : FullImageTeletypeStubLoaded request := stub.memory_frame requestFrame.2.2.1
  obtain ⟨first, firstCount, firstFrame, firstStub, firstRequest, firstAfter⟩ :=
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
  obtain ⟨second, secondCount, secondFrame, _, secondRequestEq, secondAfter⟩ :=
    fullImage_teletype_stub_full_witness (image := image) first.after secondStub secondLayout secondRequestFrame.1
  have whole := fullCompile_raw149_teletype_crlf_return compiled runtime cs entry layout layout.upper cr auxiliary
    first firstFrame second secondFrame
  refine ⟨putCharReturn (iretData second.exited), first.request, second.request, second.after,
    ?_, whole.2.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2.1, whole.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · simpa [firstCount, secondCount] using whole.2.1
  · rw [secondAfter]
    have update := congrArg
      (fun value : BiosWorld => {value with teletype := value.teletype++[second.request]}) firstAfter
    change ({keys := first.after.keys, teletype := first.after.teletype++[second.request]} : BiosWorld) =
      ({keys := world.keys, teletype := (world.teletype++[first.request])++[second.request]} : BiosWorld) at update
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using update

  · exact firstRequest.trans requestFrame.2.1
  · have lfBx : lf.regs .bx = called.regs .bx := by
      change (putLfState auxiliary (putCharDispatch afterBios)).regs .bx = _
      rw [(put_lf_frame (putCharDispatch afterBios) auxiliary).2.2.1 .bx (by decide),
        (fullImage_put_char_dispatch_frame afterBios).2.2,post.registers]
      exact requestFrame.2.2.2.2.2 .bx (by decide)
    rw [secondRequestEq,secondRequestFrame.2.1]
    have lfCharacter : readByteReg lf .al=10 := crLf.2.2.2.2.1
    simp only [teletypeRequest]
    rw [lfCharacter]
    simp only [readByteReg,byteRegWord,byteRegHigh,lfBx]

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_raw149_stub_nonCr_requests
#print axioms SlispCompiler.Correctness.fullCompile_raw149_stub_crlf_requests
