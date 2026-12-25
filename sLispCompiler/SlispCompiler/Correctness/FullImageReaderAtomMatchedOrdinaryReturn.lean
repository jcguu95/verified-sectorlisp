/- Original ReaderState matched atom returns its real caller through one
   ordinary trace, preserving original terminal32768 and high data words.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderAtomOrderedSelectionHighData
import SlispCompiler.Correctness.FullImageInternReturnBoundarySourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_reader_atom_matched_ordinary_return
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {source : AssemblyReader.ReaderState}
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {token : List Byte} {symbol : Nat} {environment : InterruptLifecycle.Environment Memory}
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
    (matching : SectorLisp.X86.firstInitialName token source.records=some symbol)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageReaderOrdinaryReturn image source (AssemblyReader.internState source token) (.atom symbol) []
      profiles haltProfile waitProfile environment before limit reserve := by
  obtain ⟨exit,cost,selected,selectionEvents,_,_,selectedFound,selectionRun,_,selectionBios,selectedIp,
    selectedAx,_,selectedBp,selectedSp,selectedResources,_,_,_,selectedDl,selectedWords,selectedHighWords,
    selectedQuiet,selectedKeyboard⟩ :=
    fullCompile_reader_atom_ordered_selection_high_data auxiliary profiles haltProfile waitProfile compiled pre keyboard covered pending found entry
      represented destination tokenEnd platform quiet
  have matchedFound : lookupLabel image.labels 33=.ok exit := by simpa [matching] using selectedFound
  have stackNat : (selected.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [selectedSp]
    exact SectorLisp.X86.word_decrement_toNat _ 2 (by have h:=pre.room.lower;omega)
  have upper : (selected.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [stackNat];have h:=pre.room.lower;have k:=pre.room.upper;omega
  obtain ⟨final,returnEvents,returnRun,_,returnBios,returnedPre,returnedIp,_,returnedSp,memory,segments,_,
    returnedRegs,returnedWords,returnedQuiet,returnedKeyboard⟩ :=
    fullCompile_intern_return_boundary_source_events source.eval.world profiles haltProfile waitProfile compiled
      selectedResources selectedKeyboard matchedFound selectedIp upper selectedQuiet.queue selectedQuiet.cursor platform selectedQuiet.toNativeReady.at_final
  have semantic : fullImageKeyboardCachedSemantic (AssemblyConcrete.readerOutput source) (BitVec.ofNat 16 (token.length+1))=
      AssemblyConcrete.readerOutput (AssemblyReader.internState source token) := by
    simp only [fullImageKeyboardCachedSemantic,AssemblyConcrete.readerOutput,AssemblyReader.internState,
      SectorLisp.X86.intern_name_existing matching]
  rw [semantic] at returnedPre
  have release : reserve-2+4=reserve+2 := by omega
  rw [release] at returnedPre
  have finalIp : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnedIp,selectedSp,BitVec.sub_add_cancel]
    exact selectedWords _ (Nat.le_refl _) pre.room.upper
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [returnedSp,selectedSp,show (4 : Word)=2+2 by decide,←BitVec.add_assoc,BitVec.sub_add_cancel]
  have finalAx : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol) := by
    rw [returnedRegs .ax (by decide) (by decide)]
    simpa [matching,SectorLisp.X86.encodePtr] using selectedAx
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyReader.internState source token).pending := by
    change SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      returnedRegs .dx (by decide) (by decide)] using selectedDl
  have finalBp : final.bus.machine.arch.regs .bp=(AssemblyReader.internState source token).eval.cache :=
    (returnedRegs .bp (by decide) (by decide)).trans selectedBp
  have highWords (offset : Word) (lower : 65532≤offset.toNat) (bound : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    simpa only [SectorLisp.X86.loadWord,memory,segments] using selectedHighWords offset lower bound
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (returnedWords offset).trans (selectedWords offset above bound)
  have bios := SectorLisp.X86.bios_execution_append selectionBios returnBios
  simp only [List.nil_append] at bios
  exact ⟨final,selectionEvents++returnEvents,cost+2,keyboardCursor,RunControl.steps_trans selectionRun returnRun,
    SectorLisp.X86.bios_execution_steps bios,bios,returnedPre,returnedKeyboard,finalIp,finalSp,finalAx,finalDl,finalBp,
    highWords 0xfffc (by decide) (by decide),highWords 0xfffe (by decide) (by decide),words,
    (selectedQuiet.toNativeReady.trans returnedQuiet.toNativeReady).fresh returnedQuiet.queue returnedQuiet.cursor⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_atom_matched_ordinary_return
