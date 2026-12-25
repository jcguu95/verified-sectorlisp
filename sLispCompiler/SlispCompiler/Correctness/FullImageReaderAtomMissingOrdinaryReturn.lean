/- General original ReaderState missing-name atom returns original
   internState, actual caller/world/ledger and both high data boundaries.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderAtomMissingCopyEntry
import SlispCompiler.Correctness.FullImageInternMovsbOrdinaryHighDataReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_reader_atom_missing_ordinary_return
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
    (nonempty : token≠[]) (missing : SectorLisp.X86.firstInitialName token source.records=none)
    (room : source.finish+token.length+1≤image.layout.symbolLimit)
    (within : source.finish+token.length+1≤limit)
    (fields : ∀ symbol car cdr,source.eval.atomicFields symbol=some (car,cdr) → symbol+3<source.finish)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageReaderOrdinaryReturn image source (AssemblyReader.internState source token) (.atom source.finish) []
      profiles haltProfile waitProfile environment before limit reserve := by
  obtain ⟨append,s,events,cost,appendFound,run,_,bios,ip,ax,di,si,cx,bp,dl,sp,resources,tokenRep,words,highWords,queue,cursor,ready,keyboardS⟩ :=
    fullCompile_reader_atom_missing_copy_entry auxiliary profiles haltProfile waitProfile compiled pre keyboard covered pending found entry
      represented destination tokenEnd missing room platform quiet
  have stackNat : (s.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [sp];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have h:=pre.room.lower;omega)
  have upper : (s.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [stackNat];have lo:=pre.room.lower;have hi:=pre.room.upper;omega
  have order : source.finish≤32768+4*source.eval.data.next := by
    have ordered:=pre.representation.spare.ordered;have bounded:=pre.representation.spare.bounded;omega
  obtain ⟨final,returnEvents,returnRun,_,returnBios,returnedPre,returnedIp,returnedAx,_,returnedSp,returnedBp,returnedDx,
    returnedHighWords,_,_,returnedWords,returnedQuiet,returnedKeyboard⟩ :=
    fullCompile_intern_movsb_ordinary_high_data_return source.eval.world profiles haltProfile waitProfile compiled resources keyboardS
      appendFound ip tokenRep nonempty si di cx order tokenEnd within fields queue cursor upper platform ready.at_final
  have semantic : nativeInternAppendedSemantic
      (fullImageKeyboardCachedSemantic (AssemblyConcrete.readerOutput source) (BitVec.ofNat 16 (token.length+1))) token=
      AssemblyConcrete.readerOutput (AssemblyReader.internState source token) := by
    simp only [nativeInternAppendedSemantic,fullImageKeyboardCachedSemantic,AssemblyConcrete.readerOutput,AssemblyReader.internState,
      SectorLisp.X86.intern_name_new missing]
  rw [semantic] at returnedPre
  have release : reserve-2+4=reserve+2 := by omega
  rw [release] at returnedPre
  have finalIp : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [returnedIp,sp,BitVec.sub_add_cancel];exact words _ (Nat.le_refl _) pre.room.upper
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by
    rw [returnedSp,sp,show (4 : Word)=2+2 by decide,←BitVec.add_assoc,BitVec.sub_add_cancel]
  have finalAx : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom source.finish) := returnedAx.trans ax
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyReader.internState source token).pending := by
    change SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,returnedDx] using dl
  have finalBp : final.bus.machine.arch.regs .bp=(AssemblyReader.internState source token).eval.cache := returnedBp.trans bp
  have high (offset : Word) (lo : 65532≤offset.toNat) (hi : offset.toNat+1<65536) :=
    (returnedHighWords offset lo hi).trans (highWords offset lo hi)
  have finalWords (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :=
    (returnedWords offset (by rw [stackNat];omega) hi).trans (words offset lo hi)
  have combined := SectorLisp.X86.bios_execution_append bios returnBios
  simp only [List.nil_append] at combined
  exact ⟨final,events++returnEvents,cost+3,keyboardCursor,RunControl.steps_trans run returnRun,
    SectorLisp.X86.bios_execution_steps combined,combined,returnedPre,returnedKeyboard,finalIp,finalSp,finalAx,finalDl,finalBp,
    high 0xfffc (by decide) (by decide),high 0xfffe (by decide) (by decide),finalWords,
    (ready.trans returnedQuiet.toNativeReady).fresh returnedQuiet.queue returnedQuiet.cursor⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_atom_missing_ordinary_return
