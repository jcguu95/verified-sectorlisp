/- Original ReaderState missing-name ordered search and actual append
   PUSH AX/MOV AX,DI, with true source/stack/high-data frames.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderAtomCountEntryHighData
import SlispCompiler.Correctness.FullImageInternOrderedMissingSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendEntrySourceEvents
import SlispCompiler.Correctness.FullImageInternAppendHighLiveData
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_reader_atom_missing_append_entry
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source : AssemblyReader.ReaderState}
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor)
    (covered : 4≤reserve)
    (pending : SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending)
    (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (represented : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch (32768+4*source.eval.data.next) token)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*source.eval.data.next+token.length))
    (tokenEnd : 32768+4*source.eval.data.next+token.length+1<65536)
    (missing : SectorLisp.X86.firstInitialName token source.records=none)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    let nextSemantic := fullImageKeyboardCachedSemantic (AssemblyConcrete.readerOutput source) (BitVec.ofNat 16 (token.length+1))
    ∃ (append : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (cost : Nat),
      lookupLabel image.labels 32=.ok append ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps cost before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution cost before.bus.machine.arch final.bus.machine.arch source.eval.world source.eval.world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (append+3) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 source.finish ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 source.finish ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 (32768+4*source.eval.data.next) ∧
      final.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1) ∧
      final.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 ∧
      FullImageInternAppendResources image nextSemantic final.bus.machine.arch
        (SectorLisp.X86.encodeCell source.eval.data.next) (BitVec.ofNat 16 source.finish) limit (reserve-4) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      final.bus.machine.prefetch.bytes=(if append%2=0 then [0x01] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (append+3+(if append%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch source.eval.world keyboardCursor := by
  dsimp only
  obtain ⟨prepared,firstEvents,searchFound,firstRun,_,firstBios,preparedIp,_,preparedResources,
    preparedToken,_,preparedSp,_,preparedDi,preparedBp,preparedDl,preparedWords,preparedSi,scan,preparedHighWords,
    preparedQueue,preparedCursor,preparedReady,preparedKeyboard⟩ :=
    fullCompile_reader_atom_count_entry_high_data auxiliary profiles haltProfile waitProfile compiled pre keyboard (by omega)
      pending found entry represented destination tokenEnd platform quiet
  have queue : prepared.bus.machine.prefetch.bytes=(if (target+20)%2=0 then [] else [0x89]) := by simpa [Nat.add_mod] using preparedQueue
  have cursor : prepared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+20+2+(if (target+20)%2=0 then 0 else 1)) := by
    simpa [Nat.add_mod,Nat.add_assoc] using preparedCursor
  obtain ⟨append,lastCount,search,lastEvents,appendFound,lastRun,lastBios,searchIp,searchSi,searchDi,searchCx,searchAx,searchBp,
    searchDx,searchSp,searchMemory,searchSegments,resources,_,searchToken,searchWords,searchQuiet,searchKeyboard⟩ :=
    fullCompile_intern_ordered_missing_source_events source.eval.world profiles haltProfile waitProfile compiled preparedResources preparedKeyboard
      searchFound (by simpa [Nat.add_assoc] using preparedIp) preparedToken queue cursor scan preparedSi preparedDi preparedBp
      (fullImage_source_scratch_count_bound preparedToken) missing platform preparedReady.at_final
  have sp := searchSp.trans preparedSp
  have words (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :=
    (searchWords offset).trans (preparedWords offset lo hi)
  have searchHighWords (offset : Word) (lo : 65532≤offset.toNat) (hi : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord search.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    simpa only [SectorLisp.X86.loadWord,searchMemory,searchSegments] using preparedHighWords offset lo hi
  obtain ⟨middle,final,first,second,appendRun,_,_,appendBios,appendArch,_,finalIp,finalAx,finalSp,regs,_,_,_,
    postResources,postToken,postWords,finalQueue,finalCursor,appendReady,finalKeyboard⟩ :=
    fullCompile_intern_append_entry_source_events source.eval.world profiles haltProfile waitProfile compiled resources searchKeyboard searchToken
      (show 32768≤32768+4*source.eval.data.next by omega) (show 2+(reserve-4)≤reserve-2 by omega) appendFound searchIp
      searchQuiet.queue (searchQuiet.cursor.trans searchIp) platform searchQuiet.toNativeReady.at_final
  have stackNat : (search.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have lower:=pre.room.lower;omega)
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 := by
    rw [finalSp,sp]
    simpa only [BitVec.sub_sub] using congrArg (fun n : Word => before.bus.machine.arch.regs .sp-n) (show (2 : Word)+2=4 by decide)
  rw [searchAx] at postResources
  have finalWords (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :=
    (postWords offset (by rw [stackNat];omega) hi).trans (words offset lo hi)
  have highWords (offset : Word) (lo : 65532≤offset.toNat) (hi : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    have push := fullImage_intern_append_push_high_live_word resources lo hi
    have frame : SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord search.bus.machine.arch .ds offset := by
      rw [appendArch];exact push
    exact frame.trans (searchHighWords offset lo hi)
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      regs .dx (by decide) (by decide),searchDx] using preparedDl
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append firstBios lastBios) appendBios
  simp only [List.nil_append] at bios
  exact ⟨append,final,firstEvents++lastEvents++[first,second],7+lastCount+2,appendFound,
    RunControl.steps_trans (RunControl.steps_trans firstRun lastRun) appendRun,SectorLisp.X86.bios_execution_steps bios,bios,
    finalIp,finalAx.trans searchDi,(regs .di (by decide) (by decide)).trans searchDi,
    (regs .si (by decide) (by decide)).trans searchSi,(regs .cx (by decide) (by decide)).trans searchCx,
    (regs .bp (by decide) (by decide)).trans (searchBp.trans preparedBp),finalDl,stack,postResources,postToken,
    finalWords,highWords,finalQueue,finalCursor,(preparedReady.trans searchQuiet.toNativeReady).trans appendReady,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_atom_missing_append_entry
