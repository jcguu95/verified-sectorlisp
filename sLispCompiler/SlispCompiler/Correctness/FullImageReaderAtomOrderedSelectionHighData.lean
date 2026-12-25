/- General original ReaderState ordinary ordered Intern selection, including
   first-match duplicates and complete absence. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderAtomCountEntryHighData
import SlispCompiler.Correctness.FullImageInternOrderedMatchSourceEvents
import SlispCompiler.Correctness.FullImageInternOrderedMissingSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_reader_atom_ordered_selection_high_data
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source : AssemblyReader.ReaderState}
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor)
    (covered : 2≤reserve)
    (pending : SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending)
    (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (represented : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch (32768+4*source.eval.data.next) token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*source.eval.data.next+token.length))
    (tokenEnd : 32768+4*source.eval.data.next+token.length+1<65536)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    let nextSemantic := fullImageKeyboardCachedSemantic (AssemblyConcrete.readerOutput source) (BitVec.ofNat 16 (token.length+1))
    ∃ (exit count : Nat) (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 12=.ok target ∧ lookupLabel image.labels 30=.ok (target+20) ∧
      lookupLabel image.labels (if (SectorLisp.X86.firstInitialName token source.records).isSome then 33 else 32)=.ok exit ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world source.eval.world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 exit ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 ((SectorLisp.X86.firstInitialName token source.records).getD source.finish) ∧
      final.bus.machine.arch.regs .cx=(if (SectorLisp.X86.firstInitialName token source.records).isSome then 0 else BitVec.ofNat 16 (token.length+1)) ∧
      final.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      FullImageInternSearchResources image nextSemantic final.bus.machine.arch (SectorLisp.X86.encodeCell source.eval.data.next) limit (reserve-2) ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch 0 source.records source.finish ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell source.eval.data.next ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch source.eval.world keyboardCursor := by
  dsimp only
  obtain ⟨prepared,firstEvents,searchFound,firstRun,_,firstBios,preparedIp,_,preparedResources,
    preparedToken,saved,preparedSp,_,preparedDi,preparedBp,preparedDl,preparedWords,preparedSi,scan,
    preparedHighWords,preparedQueue,preparedCursor,preparedReady,preparedKeyboard⟩ :=
    fullCompile_reader_atom_count_entry_high_data auxiliary profiles haltProfile waitProfile compiled pre keyboard covered pending found entry
      represented destination tokenEnd platform quiet
  have queue : prepared.bus.machine.prefetch.bytes=(if (target+20)%2=0 then [] else [0x89]) := by
    simpa [Nat.add_mod] using preparedQueue
  have cursor : prepared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+20+2+(if (target+20)%2=0 then 0 else 1)) := by
    simpa [Nat.add_mod,Nat.add_assoc] using preparedCursor
  have entryCount : prepared.bus.machine.arch.ip=BitVec.ofNat 16 ((target+20)+2) := by
    simpa [Nat.add_assoc] using preparedIp
  have sourceSi : prepared.bus.machine.arch.regs .si=BitVec.ofNat 16 (32768+4*source.eval.data.next) := preparedSi
  have destination : prepared.bus.machine.arch.regs .di=BitVec.ofNat 16 0 := preparedDi
  have lengthBound := fullImage_source_scratch_count_bound preparedToken
  cases outcome : SectorLisp.X86.firstInitialName token source.records with
  | none =>
    obtain ⟨exit,lastCount,final,lastEvents,exitFound,lastRun,lastBios,finalIp,_,_,finalCx,finalAx,bp,dx,sp,memory,segments,resources,
      finalScan,finalToken,finalWords,finalQuiet,finalKeyboard⟩ :=
      fullCompile_intern_ordered_missing_source_events _ profiles haltProfile waitProfile compiled preparedResources preparedKeyboard
        searchFound entryCount preparedToken queue cursor scan sourceSi destination preparedBp lengthBound outcome platform preparedReady.at_final
    have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell source.eval.data.next := by
      rw [sp];exact (finalWords _).trans saved
    have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending := by
      simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,ite_false,Nat.div_one]
      rw [dx];simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,ite_false,Nat.div_one] using preparedDl
    have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
      (finalWords offset).trans (preparedWords offset above bound)
    have highWords (offset : Word) (lower : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
      simpa only [SectorLisp.X86.loadWord,memory,segments] using preparedHighWords offset lower upper
    have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
    simp only [List.append_nil] at bios
    exact ⟨exit,7+lastCount,final,firstEvents++lastEvents,found,searchFound,
      by simpa [outcome] using exitFound,RunControl.steps_trans firstRun lastRun,SectorLisp.X86.bios_execution_steps bios,bios,
      finalIp,by simpa [outcome] using finalAx,by simpa [outcome] using finalCx,bp.trans preparedBp,sp.trans preparedSp,
      resources,finalScan,finalToken,finalSaved,finalDl,words,highWords,
      (preparedReady.trans finalQuiet.toNativeReady).fresh finalQuiet.queue finalQuiet.cursor,finalKeyboard⟩
  | some chosen =>
    obtain ⟨exit,lastCount,final,lastEvents,exitFound,lastRun,lastBios,finalIp,finalAx,finalCx,bp,dx,sp,memory,segments,resources,
      finalScan,finalToken,finalWords,finalQuiet,finalKeyboard⟩ :=
      fullCompile_intern_ordered_match_source_events _ profiles haltProfile waitProfile compiled preparedResources preparedKeyboard
        searchFound entryCount preparedToken queue cursor scan sourceSi destination preparedBp lengthBound outcome platform preparedReady.at_final
    have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell source.eval.data.next := by
      rw [sp];exact (finalWords _).trans saved
    have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending := by
      simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,ite_false,Nat.div_one]
      rw [dx];simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,ite_false,Nat.div_one] using preparedDl
    have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
      (finalWords offset).trans (preparedWords offset above bound)
    have highWords (offset : Word) (lower : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
      simpa only [SectorLisp.X86.loadWord,memory,segments] using preparedHighWords offset lower upper
    have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
    simp only [List.append_nil] at bios
    exact ⟨exit,7+lastCount,final,firstEvents++lastEvents,found,searchFound,
      by simpa [outcome] using exitFound,RunControl.steps_trans firstRun lastRun,SectorLisp.X86.bios_execution_steps bios,bios,
      finalIp,by simpa [outcome] using finalAx,by simpa [outcome] using finalCx,bp.trans preparedBp,sp.trans preparedSp,
      resources,finalScan,finalToken,finalSaved,finalDl,words,highWords,
      (preparedReady.trans finalQuiet.toNativeReady).fresh finalQuiet.queue finalQuiet.cursor,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_atom_ordered_selection_high_data
