import SlispCompiler.Correctness.FullImageListReaderStateScanSourceEvents
import SlispCompiler.Correctness.FullImageListNonclosingObjectNativeSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
/- Source headBudget proves live guard room while actual CALL keeps all
   reserve-2 resources for the later tail. No fixed15906 or source success
   oracle. Aided by Muse Spark and Codex. -/
theorem fullCompile_list_reader_state_head_entry_source_events
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source : AssemblyReader.ReaderState}
    {before : InputControl.State Memory} {limit reserve target headBudget : Nat} {keyboardCursor : Word}
    {result : SectorLisp.X86.TokenScanResult} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor)
    (localHead : 16≤headBudget) (covered : 2+headBudget≤reserve)
    (found : lookupLabel image.labels 8=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (pending : SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending)
    (safe : (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+2+headBudget≤(before.bus.machine.arch.regs .sp).toNat)
    (scratchRoom : 32768+4*source.eval.data.next+source.eval.world.keys.length+2<65534)
    (bufferRoom : 32768+4*source.eval.data.next+source.eval.world.keys.length+1≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat)
    (observed : SectorLisp.X86.scanToken source.pending [] source.eval.world.keys=some result) (nonclosing : result.token≠[41])
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (objectTarget : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      lookupLabel image.labels (if result.token=[40] then 8 else 12)=.ok objectTarget ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world
        (AssemblyReader.scanState fullImageReaderContext source result).eval.world
        (AssemblyReader.scanEvents fullImageReaderContext source result) ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput (AssemblyReader.scanState fullImageReaderContext source result)) final.bus.machine.arch limit (reserve-2) ∧
      FullImageKeyboardEnvironment final.bus.machine.arch (AssemblyReader.scanState fullImageReaderContext source result).eval.world finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) result.token ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (objectTarget+12) ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=298 ∧
      (SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc).toNat+headBudget≤(final.bus.machine.arch.regs .sp).toNat ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧ final.bus.machine.arch.regs .bp=result.cache.word ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*source.eval.data.next+result.token.length) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,scanEvents,scanCount,middleCursor,scanRun,scanCore,scanBios,middlePre,middleKeyboard,middleToken,
    middleIp,middleSp,middleDl,middleBp,middleBuffer,middleBoundary,middleWords,middleQuiet,middleDi,middleOpening,middleClosing,middleCx⟩ :=
    fullCompile_list_reader_state_scan_source_events auxiliary profiles haltProfile waitProfile compiled pre keyboard (by omega) found entry pending
      (by omega) scratchRoom bufferRoom observed platform quiet
  have callSafe : (SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffc).toNat+2≤(middle.bus.machine.arch.regs .sp).toNat := by
    rw [middleBoundary,middleSp];omega
  obtain ⟨objectTarget,final,callEvents,objectFound,callRun,callCore,callBios,callIp,callSp,saved,registers,
    callPre,callToken,callKeyboard,callBuffer,callBoundary,callWords,callQuiet⟩ :=
    fullCompile_list_nonclosing_object_native_source_events _ profiles haltProfile waitProfile compiled middlePre middleKeyboard
      (childReserve:=reserve-2) (by omega) middleIp middleToken (by omega) middleOpening middleClosing nonclosing callSafe
      platform {middleQuiet with inputs:=rfl}
  have originalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by rw [callSp,middleSp]
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have headSafe : (SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc).toNat+headBudget≤(final.bus.machine.arch.regs .sp).toNat := by
    rw [callBoundary,middleBoundary,originalSp]
    change (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+headBudget≤(before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat
    rw [SectorLisp.X86.word_decrement_toNat _ 2 lower];omega
  have dl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,registers .dx (by decide)]
    exact middleDl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (callWords offset (by rw [middleSp];exact above) bound).trans (middleWords offset above bound)
  have bios := SectorLisp.X86.bios_execution_append scanBios callBios
  simp only [List.append_nil] at bios
  exact ⟨objectTarget,final,scanEvents++callEvents,scanCount+9,middleCursor,objectFound,RunControl.steps_trans scanRun callRun,
    SectorLisp.X86.bios_execution_steps bios,bios,callPre,callKeyboard,callToken,callIp,originalSp,saved,headSafe,dl,
    (registers .bp (by decide)).trans middleBp,(registers .di (by decide)).trans middleDi,
    callBuffer.trans middleBuffer,callBoundary.trans middleBoundary,words,
    {callQuiet with inputs:=callQuiet.inputs.trans middleQuiet.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_reader_state_head_entry_source_events
