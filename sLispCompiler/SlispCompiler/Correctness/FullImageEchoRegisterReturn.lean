import SlispCompiler.Correctness.FullImageEchoCallerByteFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Actual echo retains every register outside AX/DX/SP at the same resource, BIOS and memory endpoint.
Aided by Muse Spark and Codex. -/
private theorem compiled_layout {text : String} {image : Image} {semantic : RuntimeEvalState}
    {before : State} {limit reserve : Nat} (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 6 ≤ reserve) : InterruptLayout before := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  exact ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
private theorem stub_environment {text : String} {image : Image}
    {semantic : RuntimeEvalState} {before : State} {limit reserve : Nat} {cursor : Word}
    (world : BiosWorld) (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before limit reserve) (covered : 6 ≤ reserve)
    (environment : FullImageKeyboardEnvironment before world cursor) (function : readByteReg before .ah = 14) :
    ∃ witness : TeletypeFirmwareWitness before world,
      witness.firmwareCount = 0 ∧ FullImageTeletypeFirmwareFrame image before witness.exited witness.image ∧
      FullImageExecutionPre image semantic (iretData witness.exited) limit reserve ∧
      FullImageKeyboardEnvironment (iretData witness.exited) witness.after cursor ∧
      (∀ reg, (iretData witness.exited).regs reg = before.regs reg) ∧
      witness.request = teletypeRequest before ∧
      witness.after = {world with teletype := world.teletype++[witness.request]} := by
  have ss : before.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]
    rfl
  have layout : InterruptLayout before := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  obtain ⟨witness, count, abi, returned, stub, request, after⟩ :=
    fullImage_teletype_stub_common world compiled pre covered environment.stub function
  have machine := fullImage_echo_zero_machine_frame layout witness count
  have keys : witness.after.keys = world.keys := by rw [after]
  exact ⟨witness, count, abi, returned,
    ⟨fullImage_scratch_keyboard_queue machine.1 environment.queue keys,
      fullImage_scratch_keyboard_code machine.1 environment.code,
      fullImage_scratch_keyboard_vector machine.1 (by have lower := layout.lower; omega) environment.vector, stub⟩,
    machine.2.1, request, after⟩

private theorem return_dl (before : State) :
    readByteReg (putCharReturn before) .dl = readByteReg before .al := by
  simp only [readByteReg, byteRegWord, byteRegHigh, Bool.false_eq_true, ite_false]
  rw [(fullImage_echo_return_machine_frame before).2.2.2.1]
/-- Initial IRET stub constructs non-CR echo/return and restores all resources
at the actual endpoint, including the two-byte caller reserve. -/
theorem fullCompile_raw149_stub_nonCr_registers {text : String} {image : Image}
    {semantic : RuntimeEvalState} {called : State} {world : BiosWorld} {limit reserve : Nat} {cursor : Word}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic called limit reserve)
    (covered : 6 ≤ reserve) (entry : called.ip = 149)
    (upper : (called.regs .sp).toNat+3 < 32768)
    (environment : FullImageKeyboardEnvironment called world cursor) (notCr : readByteReg called .al ≠ 13) :
    ∃ returned request after,
      SectorLisp.X86.BiosExecution 7 called returned world after [.teletype request] ∧
      FullImageExecutionPre image semantic returned limit (reserve+2) ∧
      request.character = readByteReg called .al ∧
      returned.ip = loadWord called .ss (called.regs .sp) ∧
      returned.regs .sp = called.regs .sp+2 ∧
      after = {world with teletype := world.teletype++[request]} ∧
      FullImageKeyboardEnvironment returned after cursor ∧
      returned.regs .ax = called.regs .dx ∧ returned.regs .bp = called.regs .bp ∧
      readByteReg returned .dl = normalizeEchoByte (readByteReg called .al) ∧
      FullImageEchoMemoryFrame called returned ∧
      (∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → returned.regs reg = called.regs reg) := by
  have requestPre := fullImage_echo_request_common compiled pre
  have frame := put_char_request_frame called
  have requestEnvironment := environment.memory_frame frame.2.2.1
  obtain ⟨witness, count, abi, afterPre, afterEnvironment, registers, requestEq, afterEq⟩ :=
    stub_environment world compiled requestPre covered requestEnvironment frame.1
  have scratch := fullImage_echo_zero_machine_frame (compiled_layout compiled requestPre covered) witness count
  have ss : called.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout called := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  have prefixRun := fullCompile_raw149_teletype_prefix compiled pre.runtimeWrites pre.codeSegment entry layout pre.room.upper witness
  have post := prefixRun.2.2.2.1
  have character := put_char_trace_character post
  have afterNotCr : readByteReg (iretData witness.exited) .al ≠ 13 := by rw [character]; exact notCr
  have suffix := fullCompile_raw149_teletype_nonCr_return compiled pre.runtimeWrites pre.codeSegment entry layout pre.room.upper witness abi afterNotCr
  have sp : (iretData witness.exited).regs .sp = called.regs .sp :=
    post.stack.trans (frame.2.2.2.2.2 .sp (by decide))
  have returnedPre := fullImage_echo_return_common compiled afterPre (by rw [sp]; exact upper)
  have tail := fullImage_echo_return_machine_frame (iretData witness.exited)
  refine ⟨putCharReturn (iretData witness.exited), witness.request, witness.after, ?_, returnedPre,
    ?_, suffix.2.2.2.1, suffix.2.2.2.2, ?_, afterEnvironment.memory_frame tail.1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [count] using suffix.2.1
  · rw [requestEq, frame.2.1]; rfl
  · exact afterEq
  · exact tail.2.2.1.trans ((registers .dx).trans (frame.2.2.2.2.2 .dx (by decide)))
  · exact (tail.2.2.2.2.2.1 .bp (by decide) (by decide) (by decide)).trans
      ((registers .bp).trans (frame.2.2.2.2.2 .bp (by decide)))
  · rw [return_dl, character]
    simp only [normalizeEchoByte]
    split
    · rename_i cr
      exact False.elim (notCr cr)
    · rfl
  · refine ⟨tail.2.1.trans (scratch.1.segments.trans frame.2.2.2.1), ?_⟩
    intro point outside
    rw [tail.1]
    exact (scratch.1.bytes point (by rw [frame.2.2.2.2.2 .sp (by decide)]; exact outside)).trans
      (congrFun frame.2.2.1 point)

  · intro reg notAx notDx notSp
    exact (tail.2.2.2.2.2.1 reg notAx notDx notSp).trans
      ((registers reg).trans (frame.2.2.2.2.2 reg notAx))

/-- Both CR/LF stub services preserve complete current resources, and actual
RET restores caller room at the same thirteen-step endpoint. -/
theorem fullCompile_raw149_stub_crlf_registers {text : String} {image : Image}
    {semantic : RuntimeEvalState} {called : State} {world : BiosWorld} {limit reserve : Nat} {cursor : Word}
    (compiled : Full.compile text = .ok image) (pre : FullImageExecutionPre image semantic called limit reserve)
    (covered : 6 ≤ reserve) (entry : called.ip = 149)
    (upper : (called.regs .sp).toNat+3 < 32768)
    (environment : FullImageKeyboardEnvironment called world cursor) (cr : readByteReg called .al = 13) (auxiliary : Bool) :
    ∃ returned first second after,
      SectorLisp.X86.BiosExecution 13 called returned world after [.teletype first, .teletype second] ∧
      FullImageExecutionPre image semantic returned limit (reserve+2) ∧
      first.character = 13 ∧ second.character = 10 ∧
      returned.ip = loadWord called .ss (called.regs .sp) ∧
      returned.regs .sp = called.regs .sp+2 ∧
      after = {world with teletype := world.teletype++[first,second]} ∧
      FullImageKeyboardEnvironment returned after cursor ∧
      returned.regs .ax = called.regs .dx ∧ returned.regs .bp = called.regs .bp ∧
      readByteReg returned .dl = normalizeEchoByte (readByteReg called .al) ∧
      FullImageEchoMemoryFrame called returned ∧
      (∀ reg, reg ≠ .ax → reg ≠ .dx → reg ≠ .sp → returned.regs reg = called.regs reg) := by
  have requestPre := fullImage_echo_request_common compiled pre
  have frame := put_char_request_frame called
  have requestEnvironment := environment.memory_frame frame.2.2.1
  obtain ⟨first, firstCount, firstFrame, firstPre, firstEnvironment, firstRegs, _, firstAfter⟩ :=
    stub_environment world compiled requestPre covered requestEnvironment frame.1
  have firstScratch := fullImage_echo_zero_machine_frame (compiled_layout compiled requestPre covered) first firstCount
  have ss : called.segments .ss = 0x7c0 := by
    rw [pre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have layout : InterruptLayout called := ⟨ss, by have lower := pre.room.lower; omega, pre.room.upper⟩
  have prefixRun := fullCompile_raw149_teletype_prefix compiled pre.runtimeWrites pre.codeSegment entry layout pre.room.upper first
  have post := prefixRun.2.2.2.1
  have firstCr : readByteReg (iretData first.exited) .al = 13 := (put_char_trace_character post).trans cr
  have lfPre := fullImage_echo_lf_common compiled firstPre auxiliary
  have crLf := fullCompile_raw149_cr_to_lf compiled firstPre.runtimeWrites firstPre.codeSegment post.entry firstCr auxiliary (world := first.after)
  let lf := putLfState auxiliary (putCharDispatch (iretData first.exited))
  have lfSp : lf.regs .sp = called.regs .sp :=
    crLf.2.2.2.2.2.1.trans (post.stack.trans (frame.2.2.2.2.2 .sp (by decide)))
  have lfMemory : lf.memory = (iretData first.exited).memory := by
    exact (put_lf_frame (putCharDispatch (iretData first.exited)) auxiliary).1.trans
      (by
        have compareMemory : (putCharCompare (iretData first.exited)).memory=(iretData first.exited).memory := by
          change (byteAluData _ .cmp .al _).memory=_
          rw [byteAlu_memory]; rfl
        by_cases taken : conditionHolds (putCharCompare (iretData first.exited)).flags .equal=true
        · simp [putCharDispatch, SectorLisp.X86.execute, setIp, taken, compareMemory]
        · simp [putCharDispatch, SectorLisp.X86.execute, setIp, taken, compareMemory])
  have lfEnvironment := firstEnvironment.memory_frame lfMemory
  have secondRequestPre := fullImage_echo_request_common compiled lfPre
  have secondFrame := put_char_request_frame lf
  have secondRequestEnvironment := lfEnvironment.memory_frame secondFrame.2.2.1
  obtain ⟨second, secondCount, secondAbi, secondPre, secondEnvironment, secondRegs, _, secondAfter⟩ :=
    stub_environment first.after compiled secondRequestPre covered secondRequestEnvironment secondFrame.1
  have secondScratch := fullImage_echo_zero_machine_frame (compiled_layout compiled secondRequestPre covered) second secondCount
  have lfSs : lf.segments .ss = 0x7c0 := by
    rw [lfPre.stackSegment, (fullCompile_loaderCertificate compiled).addresses.dataSegment]; rfl
  have lfLayout : InterruptLayout lf := ⟨lfSs, by rw [lfSp]; exact layout.lower, by rw [lfSp]; exact layout.upper⟩
  have lfCs : lf.segments .cs = BitVec.ofNat 16 image.executionSegment := lfPre.codeSegment
  have secondRun := fullCompile_raw149_teletype_prefix compiled lfPre.runtimeWrites lfCs crLf.2.2.2.1 lfLayout lfLayout.upper second
  have secondSp : (iretData second.exited).regs .sp = called.regs .sp :=
    secondRun.2.2.2.1.stack.trans ((secondFrame.2.2.2.2.2 .sp (by decide)).trans lfSp)
  have returnedPre := fullImage_echo_return_common compiled secondPre (by rw [secondSp]; exact upper)
  have tail := fullImage_echo_return_machine_frame (iretData second.exited)
  have lfRegs : ∀ reg, reg ≠ .ax → lf.regs reg = (iretData first.exited).regs reg := by
    intro reg notAx
    exact ((put_lf_frame (putCharDispatch (iretData first.exited)) auxiliary).2.2.1 reg notAx).trans
      (congrFun (fullImage_echo_dispatch_machine_frame (iretData first.exited)).2.2 reg)
  have whole := fullCompile_raw149_teletype_crlf_return compiled pre.runtimeWrites pre.codeSegment entry layout pre.room.upper cr auxiliary
    first firstFrame second secondAbi
  refine ⟨putCharReturn (iretData second.exited), first.request, second.request, second.after,
    ?_, returnedPre, whole.2.2.2.1, whole.2.2.2.2.1, whole.2.2.2.2.2.1, whole.2.2.2.2.2.2, ?_, secondEnvironment.memory_frame tail.1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [firstCount, secondCount] using whole.2.1
  · rw [secondAfter]
    have update := congrArg (fun value : BiosWorld => {value with teletype := value.teletype++[second.request]}) firstAfter
    change ({keys := first.after.keys, teletype := first.after.teletype++[second.request]} : BiosWorld) =
      ({keys := world.keys, teletype := (world.teletype++[first.request])++[second.request]} : BiosWorld) at update
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using update
  · exact tail.2.2.1.trans ((secondRegs .dx).trans
      ((secondFrame.2.2.2.2.2 .dx (by decide)).trans ((lfRegs .dx (by decide)).trans
        ((firstRegs .dx).trans (frame.2.2.2.2.2 .dx (by decide))))))
  · exact (tail.2.2.2.2.2.1 .bp (by decide) (by decide) (by decide)).trans
      ((secondRegs .bp).trans ((secondFrame.2.2.2.2.2 .bp (by decide)).trans
        ((lfRegs .bp (by decide)).trans ((firstRegs .bp).trans (frame.2.2.2.2.2 .bp (by decide))))))
  · rw [return_dl, put_char_trace_character secondRun.2.2.2.1, crLf.2.2.2.2.1, cr]
    rfl
  · have lfSegments : lf.segments = (iretData first.exited).segments :=
      (put_lf_frame (putCharDispatch (iretData first.exited)) auxiliary).2.1.trans
        (fullImage_echo_dispatch_machine_frame (iretData first.exited)).2.1
    refine ⟨tail.2.1.trans (secondScratch.1.segments.trans
      (secondFrame.2.2.2.1.trans (lfSegments.trans (firstScratch.1.segments.trans frame.2.2.2.1)))), ?_⟩
    intro point outside
    rw [tail.1]
    calc
      (iretData second.exited).memory point = (putCharRequestState lf).memory point :=
        secondScratch.1.bytes point (by rw [secondFrame.2.2.2.2.2 .sp (by decide), lfSp]; exact outside)
      _ = lf.memory point := congrFun secondFrame.2.2.1 point
      _ = (iretData first.exited).memory point := congrFun lfMemory point
      _ = (putCharRequestState called).memory point :=
        firstScratch.1.bytes point (by rw [frame.2.2.2.2.2 .sp (by decide)]; exact outside)
      _ = called.memory point := congrFun frame.2.2.1 point
  · intro reg notAx notDx notSp
    exact (tail.2.2.2.2.2.1 reg notAx notDx notSp).trans
      ((secondRegs reg).trans ((secondFrame.2.2.2.2.2 reg notAx).trans
        ((lfRegs reg notAx).trans ((firstRegs reg).trans (frame.2.2.2.2.2 reg notAx)))))

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_raw149_stub_nonCr_registers
#print axioms SlispCompiler.Correctness.fullCompile_raw149_stub_crlf_registers
