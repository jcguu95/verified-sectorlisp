import SlispCompiler.Correctness.FullImageListReaderStateScanSourceEvents
import SlispCompiler.Correctness.FullImageReaderOrdinaryReturnContract
import SlispCompiler.Correctness.FullImageListCloseDispatchSourceEvents
import SlispCompiler.Correctness.FullImageListNilReturnBoundarySourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
/- General original ReaderState closing scanner/CMP/JE/XOR/RET constructs
   the source NIL output and actual caller return with ordinary events.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_reader_state_nil_source_return
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source : AssemblyReader.ReaderState}
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {result : SectorLisp.X86.TokenScanResult} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor)
    (covered : 14≤reserve) (found : lookupLabel image.labels 8=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (pending : SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending)
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+2≤(before.bus.machine.arch.regs .sp).toNat)
    (scratchRoom : 32768+4*source.eval.data.next+source.eval.world.keys.length+2<65534)
    (bufferRoom : 32768+4*source.eval.data.next+source.eval.world.keys.length+1≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (observed : SectorLisp.X86.scanToken source.pending [] source.eval.world.keys=some result)
    (closing : result.token=[41]) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageReaderOrdinaryReturn image source (AssemblyReader.scanState fullImageReaderContext source result)
      (.atom 0) (AssemblyReader.scanEvents fullImageReaderContext source result)
      profiles haltProfile waitProfile environment before limit reserve := by
  obtain ⟨middle,scanEvents,scanCount,middleCursor,scanRun,scanCore,scanBios,middlePre,middleKeyboard,middleToken,
    middleIp,middleSp,middleDl,middleBp,middleBuffer,middleBoundary,middleWords,middleQuiet,middleDi,middleOpening,middleClosing,middleCx⟩ :=
    fullCompile_list_reader_state_scan_source_events auxiliary profiles haltProfile waitProfile compiled pre keyboard covered found entry
      pending safe scratchRoom bufferRoom observed platform quiet
  obtain ⟨compared,dispatched,dispatchEvents,dispatchRun,dispatchLength,dispatchCore,dispatchBios,cmpArch,dispatchArch,
    dispatchIp,dispatchRegs,dispatchMemory,dispatchSegments,dispatchPre,dispatchToken,dispatchWords,dispatchPrefetch,dispatchReady,dispatchKeyboard⟩ :=
    fullCompile_list_close_dispatch_source_events _ profiles haltProfile waitProfile compiled middlePre middleKeyboard middleIp
      middleToken platform {middleQuiet with inputs:=rfl}
  have closingByte := middleClosing.mpr closing
  have closedIp : dispatched.bus.machine.arch.ip=371 := by simpa only [closingByte,↓reduceIte] using dispatchIp
  have closedPrefetch : dispatched.bus.machine.prefetch={bytes:=[],nextOffset:=371} := by
    simpa only [closingByte,↓reduceIte] using dispatchPrefetch
  have closedQuiet : FullImageGcRecursiveEventQuiet middle dispatched := dispatchReady.fresh
    (by rw [closedPrefetch]) (by rw [closedPrefetch,closedIp])
  obtain ⟨final,nilEvents,nilRun,nilLength,nilCore,nilBios,finalPre,finalKeyboard,finalIp,finalSp,finalAx,finalMemory,
    finalSegments,finalRegs,finalWords,finalQuiet⟩ :=
    fullCompile_list_nil_return_boundary_source_events _ profiles haltProfile waitProfile compiled dispatchPre dispatchKeyboard closedIp
      platform {closedQuiet with inputs:=rfl}
  have originalSp : dispatched.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := (congrFun dispatchRegs .sp).trans middleSp
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (finalWords offset).trans ((dispatchWords offset).trans (middleWords offset above bound))
  have ip : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [finalIp,originalSp];exact (dispatchWords _).trans (middleWords _ (Nat.le_refl _) pre.room.upper)
  have dl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyReader.scanState fullImageReaderContext source result).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      finalRegs .dx (by decide) (by decide),congrFun dispatchRegs .dx]
    exact middleDl
  have bp : final.bus.machine.arch.regs .bp=(AssemblyReader.scanState fullImageReaderContext source result).eval.cache :=
    (finalRegs .bp (by decide) (by decide)).trans ((congrFun dispatchRegs .bp).trans middleBp)
  have memory : final.bus.machine.arch.memory=middle.bus.machine.arch.memory := finalMemory.trans dispatchMemory
  have segments : final.bus.machine.arch.segments=middle.bus.machine.arch.segments := finalSegments.trans dispatchSegments
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact middleBoundary
  have buffer : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact middleBuffer
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append scanBios dispatchBios) nilBios
  simp only [List.append_nil] at bios
  exact ⟨final,scanEvents++dispatchEvents++nilEvents,scanCount+2+2,middleCursor,
    RunControl.steps_trans (RunControl.steps_trans scanRun dispatchRun) nilRun,SectorLisp.X86.bios_execution_steps bios,bios,
    finalPre,finalKeyboard,ip,by rw [finalSp,originalSp],finalAx,dl,bp,boundary,buffer,words,
    {finalQuiet with inputs:=finalQuiet.inputs.trans (dispatchReady.inputs.trans middleQuiet.inputs)}⟩

theorem fullCompile_list_nil_ordinary_return_contract {text : String} {image : Image}
    {source : AssemblyReader.ReaderState} {result : SectorLisp.X86.TokenScanResult}
    (compiled : Full.compile text=.ok image)
    (observed : SectorLisp.X86.scanToken source.pending [] source.eval.world.keys=some result) (closing : result.token=[41]) :
    FullImageListOrdinaryReturnContract image source (AssemblyReader.scanState fullImageReaderContext source result)
      (.atom 0) (AssemblyReader.scanEvents fullImageReaderContext source result) AssemblyReader.localStackAllowance := by
  intro auxiliary profiles haltProfile waitProfile before limit reserve target keyboardCursor environment pre keyboard covered pending
    found entry safe scratchRoom bufferRoom capacity room within fields platform quiet
  have allowance : 16≤reserve := covered
  change (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+16≤(before.bus.machine.arch.regs .sp).toNat at safe
  exact fullCompile_list_reader_state_nil_source_return auxiliary profiles haltProfile waitProfile compiled pre keyboard
    (by omega) found entry pending (by omega) scratchRoom bufferRoom observed closing platform quiet
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_reader_state_nil_source_return
#print axioms SlispCompiler.Correctness.fullCompile_list_nil_ordinary_return_contract
