/- Original ReaderState reaches ordinary native12 count-entry in seven actual
   steps, without an initial-data or scanner-history premise.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternPreparationMemorySourceEvents
import SlispCompiler.Correctness.FullImageInternSearchReloadSavedSourceEvents
import SlispCompiler.Correctness.FullImageReaderOrdinaryReturnContract
import SectorLisp.X86.InternReaderReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144

theorem fullCompile_reader_atom_count_entry_high_data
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
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels 30=.ok (target+20) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch source.eval.world source.eval.world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+22) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit (reserve-2) ∧
      FullImageInternSearchResources image nextSemantic final.bus.machine.arch (SectorLisp.X86.encodeCell source.eval.data.next) limit (reserve-2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) token ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodeCell source.eval.data.next ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.regs .cx=SectorLisp.X86.encodeCell source.eval.data.next ∧
      final.bus.machine.arch.regs .di=0 ∧ final.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodeCell source.eval.data.next ∧
      SectorLisp.X86.SymbolScanRep final.bus.machine.arch 0 source.records source.finish ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x89]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+22+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch source.eval.world keyboardCursor := by
  dsimp only
  have frontier : before.bus.machine.arch.regs .cx=SectorLisp.X86.encodeCell source.eval.data.next :=
    pre.representation.runtime.evaluation.heap.frontier
  have start : (before.bus.machine.arch.regs .cx).toNat=32768+4*source.eval.data.next := by
    rw [frontier]
    change (BitVec.ofNat 16 (32768+4*source.eval.data.next)).toNat=_
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have finish : (before.bus.machine.arch.regs .di).toNat=32768+4*source.eval.data.next+token.length := by
    rw [destination]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have indices := SectorLisp.X86.intern_reader_cache start finish (show token.length+1<65536 by omega)
  obtain ⟨prepared,firstEvents,firstRun,_,firstBios,searchFound,preparedIp,preparedPre,preparedResources,
    preparedToken,preparedSp,saved,preparedCx,preparedDi,preparedBp,preparedDx,_,preparedWords,
    _,_,preparedHighWords,preparedQueue,preparedCursor,preparedReady,preparedKeyboard⟩ :=
    fullCompile_intern_preparation_memory_source_events auxiliary source.eval.world profiles haltProfile waitProfile compiled pre keyboard
      (childReserve:=reserve-2) (by omega) found entry represented (by omega) indices platform quiet
  rw [frontier] at preparedResources saved preparedCx
  have preparedDl : SectorLisp.X86.readByteReg prepared.bus.machine.arch .dl=source.pending := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,preparedDx] using pending
  have queue : prepared.bus.machine.prefetch.bytes=(if (target+20)%2=0 then [] else [0x5e]) := by
    simpa [Nat.add_mod] using preparedQueue
  have cursor : prepared.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+20+(if (target+20)%2=0 then 0 else 1)) := by
    simpa [Nat.add_mod] using preparedCursor
  obtain ⟨middle,final,first,second,_,_,lastRun,_,_,lastBios,reloadArch,memory,segments,flags,sp,si,ip,
    resources,ready,finalQueue,finalCursorOffset⟩ :=
    fullCompile_intern_search_reload_saved_source_events
      source.eval.world
      profiles haltProfile waitProfile compiled preparedResources searchFound preparedIp queue cursor platform preparedReady.at_final
  have frame := (fullImage_intern_reload_frame prepared.bus.machine.arch).2.2.2.2.2
  have regs (reg : SectorLisp.X86.Reg) (notSp : reg≠.sp) (notSi : reg≠.si) :
      final.bus.machine.arch.regs reg=prepared.bus.machine.arch.regs reg := by
    rw [reloadArch];exact frame reg notSi
  have token : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) token := by
    refine ⟨preparedToken.bound,preparedToken.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact preparedToken.bytes i inside
    · rw [memory,segments];exact preparedToken.terminator
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+22) := by
    rw [ip,preparedIp];simp [BitVec.ofNat_add,BitVec.add_assoc]
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      Bool.false_eq_true,ite_false,Nat.div_one]
    rw [regs .dx (by decide) (by decide)]
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      Bool.false_eq_true,ite_false,Nat.div_one] using preparedDl
  have finalSaved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
      SectorLisp.X86.encodeCell source.eval.data.next := by rw [sp];simpa only [SectorLisp.X86.loadWord,memory,segments] using saved
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    simpa only [SectorLisp.X86.loadWord,memory,segments] using preparedWords offset above bound
  have highWords (offset : Word) (lower : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    simpa only [SectorLisp.X86.loadWord,memory,segments] using preparedHighWords offset lower upper
  have bios := SectorLisp.X86.bios_execution_append firstBios lastBios
  simp only [List.append_nil] at bios
  exact ⟨final,firstEvents++[first,second],searchFound,
    RunControl.steps_trans firstRun lastRun,SectorLisp.X86.bios_execution_steps bios,bios,finalIp,
    preparedPre.scratch_readonly compiled memory segments (regs .cx (by decide) (by decide))
      (regs .bp (by decide) (by decide)) sp (regs .bx (by decide) (by decide))
      (congrArg (fun f => f.direction) flags),resources,token,finalSaved,sp.trans preparedSp,
    (regs .cx (by decide) (by decide)).trans preparedCx,(regs .di (by decide) (by decide)).trans preparedDi,
    (regs .bp (by decide) (by decide)).trans preparedBp,finalDl,words,si.trans saved,
    resources.symbols,highWords,by simpa [Nat.add_mod] using finalQueue,
    by simpa [Nat.add_mod,Nat.add_assoc] using finalCursorOffset,preparedReady.trans ready,
    preparedKeyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_atom_count_entry_high_data
