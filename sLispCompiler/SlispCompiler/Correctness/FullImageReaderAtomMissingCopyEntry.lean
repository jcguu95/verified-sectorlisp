/- Actual missing-name capacity guards and POP AX reach natural MOVSB
   entry, preserving original source and live boundary frames.
   Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageReaderAtomMissingAppendEntry
import SlispCompiler.Correctness.FullImageInternAppendAddGuardSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendCmpGuardSourceEvents
import SlispCompiler.Correctness.FullImageInternAppendPopSourceEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 8000000
set_option maxRecDepth 262144
theorem fullCompile_reader_atom_missing_copy_entry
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
    (room : source.finish+token.length+1≤image.layout.symbolLimit)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    let nextSemantic := fullImageKeyboardCachedSemantic (AssemblyConcrete.readerOutput source) (BitVec.ofNat 16 (token.length+1))
    ∃ (append : Nat) (final : InputControl.State Memory) (events : List RunControl.Event) (cost : Nat),
      lookupLabel image.labels 32=.ok append ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps cost before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution cost before.bus.machine.arch final.bus.machine.arch source.eval.world source.eval.world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (append+25) ∧
      final.bus.machine.arch.regs .ax=BitVec.ofNat 16 source.finish ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 source.finish ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 (32768+4*source.eval.data.next) ∧
      final.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1) ∧
      final.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      FullImageInternSearchResources image nextSemantic final.bus.machine.arch
        (SectorLisp.X86.encodeCell source.eval.data.next) limit (reserve-2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch (32768+4*source.eval.data.next) token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      final.bus.machine.prefetch.bytes=(if append%2=0 then [0xf3] else []) ∧
      final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip+(if append%2=0 then 1 else 0) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch source.eval.world keyboardCursor := by
  dsimp only
  obtain ⟨append,s,events,cost,appendFound,run,_,bios,ip,ax,di,si,cx,bp,dl,sp,resources,representedS,words,highWords,queue,cursor,ready,keyboardS⟩ :=
    fullCompile_reader_atom_missing_append_entry auxiliary profiles haltProfile waitProfile compiled pre keyboard covered pending found entry
      represented destination tokenEnd missing platform quiet
  obtain ⟨g,guardEvents,guardRun,_,_,guardBios,guardIp,guardAx,_,guardRegs,guardMemory,guardSegments,guardResources,guardToken,
    guardWords,guardQuiet,guardKeyboard⟩ :=
    fullCompile_intern_append_add_guard_source_events source.eval.world profiles haltProfile waitProfile compiled resources keyboardS
      appendFound ip representedS ax cx room queue cursor platform ready.at_final
  obtain ⟨c,cmpEvents,cmpRun,_,_,cmpBios,cmpIp,_,_,cmpRegs,cmpMemory,cmpSegments,cmpResources,cmpToken,cmpWords,cmpQuiet,cmpKeyboard⟩ :=
    fullCompile_intern_append_cmp_guard_source_events source.eval.world profiles haltProfile waitProfile compiled guardResources guardKeyboard
      appendFound guardIp guardToken guardAx room guardQuiet.queue (guardQuiet.cursor.trans guardIp) platform guardQuiet.toNativeReady.at_final
  have cmpSp : c.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-4 :=
    (congrFun cmpRegs .sp).trans ((guardRegs .sp (by decide)).trans sp)
  have popUpper : (c.bus.machine.arch.regs .sp).toNat+3<32768 := by
    rw [cmpSp]
    have lower:=pre.room.lower;have upper:=pre.room.upper;have bound:=(before.bus.machine.arch.regs .sp).isLt
    simp only [BitVec.toNat_sub,show (4 : Word).toNat=4 by decide];omega
  obtain ⟨final,popEvent,_,popRun,_,_,popBios,finalIp,finalAx,finalSp,popRegs,popMemory,popSegments,_,postResources,postToken,
    popWords,popQueue,popCursor,popReady,finalKeyboard⟩ :=
    fullCompile_intern_append_pop_source_events source.eval.world profiles haltProfile waitProfile compiled cmpResources cmpKeyboard
      appendFound cmpIp cmpToken popUpper cmpQuiet.queue (cmpQuiet.cursor.trans cmpIp) platform cmpQuiet.toNativeReady.at_final
  have stable (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) (notSp : reg≠.sp) :
      final.bus.machine.arch.regs reg=s.bus.machine.arch.regs reg :=
    (popRegs reg notAx notSp).trans ((congrFun cmpRegs reg).trans (guardRegs reg notAx))
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := by
    rw [finalSp,cmpSp,show (4 : Word)=2+2 by decide,←BitVec.sub_sub,BitVec.sub_add_cancel]
  have release : reserve-4+2=reserve-2 := by omega
  rw [release] at postResources
  have high (offset : Word) (lo : 65532≤offset.toNat) (hi : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    simpa only [SectorLisp.X86.loadWord,popMemory,popSegments,cmpMemory,cmpSegments,guardMemory,guardSegments] using highWords offset lo hi
  have callerWords (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :=
    (popWords offset).trans ((cmpWords offset).trans ((guardWords offset).trans (words offset lo hi)))
  have finalDl : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=source.pending := by
    simpa only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      stable .dx (by decide) (by decide)] using dl
  have combined := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append
    (SectorLisp.X86.bios_execution_append bios guardBios) cmpBios) popBios
  simp only [List.nil_append] at combined
  exact ⟨append,final,events++guardEvents++cmpEvents++[popEvent],cost+3+3+1,appendFound,
    RunControl.steps_trans (RunControl.steps_trans (RunControl.steps_trans run guardRun) cmpRun) (.next popRun (.refl _)),
    SectorLisp.X86.bios_execution_steps combined,combined,finalIp,finalAx,(stable .di (by decide) (by decide)).trans di,
    (stable .si (by decide) (by decide)).trans si,(stable .cx (by decide) (by decide)).trans cx,
    (stable .bp (by decide) (by decide)).trans bp,finalDl,stack,postResources,postToken,callerWords,high,popQueue,popCursor,
    ((ready.trans guardQuiet.toNativeReady).trans cmpQuiet.toNativeReady).trans popReady,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_reader_atom_missing_copy_entry
