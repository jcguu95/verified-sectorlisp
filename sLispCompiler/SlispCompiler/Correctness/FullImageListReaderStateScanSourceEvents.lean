import SlispCompiler.Correctness.FullImageRead8ClassifiedSourceGetListEntryEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000
/- Native8 scanner for the original ReaderState, with normalized pending
   independent of raw cache and only14 bytes local reserve.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_list_reader_state_scan_source_events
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world
        (AssemblyReader.scanState fullImageReaderContext source result).eval.world
        (AssemblyReader.scanEvents fullImageReaderContext source result) ∧
      FullImageExecutionPre image (AssemblyConcrete.readerOutput (AssemblyReader.scanState fullImageReaderContext source result)) final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch (AssemblyReader.scanState fullImageReaderContext source result).eval.world finalCursor ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) result.token ∧
      final.bus.machine.arch.ip=291 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=result.pending ∧ final.bus.machine.arch.regs .bp=result.cache.word ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*source.eval.data.next+result.token.length) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=40 ↔ result.token=[40]) ∧
      (SectorLisp.X86.readByteReg final.bus.machine.arch .al=41 ↔ result.token=[41]) ∧
      final.bus.machine.arch.regs .cx=SectorLisp.X86.encodeCell source.eval.data.next := by
  have actualObserved : SectorLisp.X86.scanToken (SectorLisp.X86.readByteReg before.bus.machine.arch .dl) [] source.eval.world.keys=some result := by
    rw [pending];exact observed
  obtain ⟨final,events,count,finalCursor,run,core,bios,finalPre,finalKeyboard,token,ip,sp,dl,bp,buffer,boundary,words,
    finalQuiet,_nonempty,_lastKey,_consumed,_bounded,_suffix,di,opening,closing,cx⟩ :=
    fullCompile_read8_classified_source_getList_entry_events auxiliary source.eval.world profiles haltProfile waitProfile
      compiled pre keyboard covered found entry safe scratchRoom bufferRoom rfl actualObserved platform quiet
  change FullImageExecutionPre image (AssemblyConcrete.readerOutput (AssemblyReader.scanState fullImageReaderContext source result)) final.bus.machine.arch limit reserve at finalPre
  have worldEq : {source.eval.world with keys:=result.remaining,teletype:=source.eval.world.teletype++fullImageSourceScanRequests source.eval.world.keys result.consumed}=
      (AssemblyReader.scanState fullImageReaderContext source result).eval.world := rfl
  have ledgerEq : fullImageSourceScanEvents source.eval.world.keys result.consumed=AssemblyReader.scanEvents fullImageReaderContext source result := rfl
  exact ⟨final,events,count,finalCursor,run,core,by simpa only [worldEq,ledgerEq] using bios,finalPre,
    by simpa only [worldEq] using finalKeyboard,token,ip,sp,dl,bp,buffer,boundary,words,finalQuiet,di,opening,closing,cx⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_list_reader_state_scan_source_events
