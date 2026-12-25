/- Generic five-step actual native Intern preparation for any represented
   token, with actual memory/high-data frames and true caller/saved frontier. Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageInternSaveCacheViewEvents
import SlispCompiler.Correctness.FullImageInternMovCacheViewEvents
import SlispCompiler.Correctness.FullImageInternSubCacheViewEvents
import SlispCompiler.Correctness.FullImageInternIncCacheViewEvents
import SlispCompiler.Correctness.FullImageInternXorSourceEvents
import SlispCompiler.Correctness.FullImageOriginalCacheViewResources
import SlispCompiler.Correctness.FullImageInternSearchResources
import SlispCompiler.Correctness.FullImageRegisterPushResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

open SectorLisp.X86 in
private theorem fullImage_intern_save_high_live_word {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : SectorLisp.X86.State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic before limit reserve) {offset : SectorLisp.X86.Word}
    (high : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
    loadWord (internSave before) .ds offset=loadWord before .ds offset := by
  have ds := pre.representation.runtime.evaluation.heap.ds
  have ss : before.segments .ss=0x7c0 := (pre.stackSegment.trans pre.dataSegment.symm).trans ds
  have lower : 2≤(before.regs .sp).toNat := by have h := pre.room.lower;omega
  have stackUpper := pre.room.upper
  have bytes (point : SectorLisp.X86.Address) (bound : 97276≤point.toNat) : (internSave before).memory point=before.memory point :=
    fullImage_register_push_byte_frame .cx (by decide) ss lower stackUpper (Or.inr (by omega))
  have point : (physical (before.segments .ds) offset).toNat=31744+offset.toNat := by rw [ds,physical_boot_toNat]
  have next : (physical (before.segments .ds) offset+1).toNat=31744+offset.toNat+1 := by
    rw [address_next_toNat (by rw [point];omega),point]
  change read16 (internSave before).memory (physical (before.segments .ds) offset)=_
  unfold loadWord read16
  rw [bytes _ (by rw [point];omega),bytes _ (by rw [next];omega)]

private theorem intern_prepare_memory_setReg_self (st : SectorLisp.X86.State) (reg : SectorLisp.X86.Reg) :
    SectorLisp.X86.setReg st reg (st.regs reg)=st := by
  have registers : (fun r => if r=reg then st.regs reg else st.regs r)=st.regs := by
    funext r;by_cases same : r=reg
    · rw [ite_eq_left same,same]
    · rw [ite_eq_right same]
  unfold SectorLisp.X86.setReg;rw [registers]

theorem fullCompile_intern_preparation_memory_source_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve childReserve : Nat} {token : List Byte}
    {keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 2+childReserve≤reserve) (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (indices : before.bus.machine.arch.regs .di-before.bus.machine.arch.regs .cx+1=BitVec.ofNat 16 (token.length+1))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    let nextSemantic := fullImageKeyboardCachedSemantic semantic (BitVec.ofNat 16 (token.length+1))
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      lookupLabel image.labels 30=.ok (target+20) ∧ final.bus.machine.arch.ip=BitVec.ofNat 16 (target+20) ∧
      FullImageExecutionPre image nextSemantic final.bus.machine.arch limit childReserve ∧
      FullImageInternSearchResources image nextSemantic final.bus.machine.arch (before.bus.machine.arch.regs .cx) limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .cx ∧
      final.bus.machine.arch.regs .cx=before.bus.machine.arch.regs .cx ∧
      final.bus.machine.arch.regs .di=0 ∧ final.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx ∧ final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.memory=(SectorLisp.X86.internSave before.bus.machine.arch).memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [] else [0x5e]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+20+(if target%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  dsimp only
  have view : FullImageExecutionPre image semantic
      (SectorLisp.X86.setReg before.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit reserve := by
    rw [intern_prepare_memory_setReg_self];exact pre
  obtain ⟨pushed,pushEvent,pushRun,_,_,pushBios,pushArch,pushIp,pushSp,pushSaved,pushRegs,pushSegments,_,pushPre,pushToken,pushWords,
    pushQueue,pushCursor,pushReady,pushKeyboard⟩ :=
    fullCompile_intern_save_cache_view_events world profiles haltProfile waitProfile compiled view keyboard covered found entry tokenRep high platform quiet
  obtain ⟨moved,moveEvent,moveRun,_,_,moveBios,_,moveIp,moveBp,moveRegs,moveMemory,moveSegments,_,movePre,moveToken,moveWords,
    moveQueue,moveCursor,moveReady,moveKeyboard⟩ :=
    fullCompile_intern_mov_cache_view_events world profiles haltProfile waitProfile compiled pushPre pushKeyboard found pushIp pushToken
      pushQueue pushCursor platform {pushReady with inputs:=rfl}
  obtain ⟨subtracted,subEvent,subRun,_,_,subBios,_,subIp,subBp,subRegs,subMemory,subSegments,_,subPre,subToken,subWords,
    subQueue,subCursor,subReady,subKeyboard⟩ :=
    fullCompile_intern_sub_cache_view_events world profiles haltProfile waitProfile compiled movePre moveKeyboard found moveIp moveToken
      moveQueue moveCursor platform {moveReady with inputs:=rfl}
  obtain ⟨incremented,incEvent,incRun,_,_,incBios,_,incIp,incBp,incRegs,incMemory,incSegments,_,incPre,incToken,incWords,
    incQueue,incCursor,incReady,incKeyboard⟩ :=
    fullCompile_intern_inc_cache_view_events world profiles haltProfile waitProfile compiled subPre subKeyboard found subIp subToken
      subQueue subCursor platform {subReady with inputs:=rfl}
  have incCount : incremented.bus.machine.arch.regs .bp=BitVec.ofNat 16 (token.length+1) := by
    rw [incBp,subBp,moveBp,moveRegs .cx (by decide),pushRegs .cx (by decide),pushRegs .di (by decide)]
    exact indices
  have incActual := fullImage_original_cache_view_resources incPre
  rw [incCount] at incActual
  obtain ⟨final,xorEvent,xorRun,_,_,xorBios,_,searchFound,finalIp,finalDi,xorRegs,xorMemory,xorSegments,_,finalPre,finalToken,finalWords,
    finalQueue,finalCursor,finalReady,finalKeyboard⟩ :=
    fullCompile_intern_xor_source_events auxiliary world profiles haltProfile waitProfile compiled incActual incKeyboard found incIp incToken
      incQueue incCursor platform {incReady with inputs:=rfl}
  have stable (reg : SectorLisp.X86.Reg) (notDi : reg≠.di) (notBp : reg≠.bp) (notSp : reg≠.sp) :
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg :=
    (xorRegs reg notDi).trans ((incRegs reg notBp).trans ((subRegs reg notBp).trans ((moveRegs reg notBp).trans (pushRegs reg notSp))))
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 :=
    (xorRegs .sp (by decide)).trans ((incRegs .sp (by decide)).trans ((subRegs .sp (by decide)).trans ((moveRegs .sp (by decide)).trans pushSp)))
  have toPushSp : final.bus.machine.arch.regs .sp=pushed.bus.machine.arch.regs .sp :=
    (xorRegs .sp (by decide)).trans ((incRegs .sp (by decide)).trans ((subRegs .sp (by decide)).trans (moveRegs .sp (by decide))))
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .cx := by
    rw [toPushSp]
    exact (finalWords _).trans ((incWords _).trans ((subWords _).trans ((moveWords _).trans pushSaved)))
  have finalCx := stable .cx (by decide) (by decide) (by decide)
  have search := finalPre.intern_search_resources compiled (saved.trans finalCx.symm)
  rw [finalCx] at search
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bound : offset.toNat+1<32768) :=
    (finalWords offset).trans ((incWords offset).trans ((subWords offset).trans ((moveWords offset).trans (pushWords offset above bound))))
  have memory : final.bus.machine.arch.memory=(SectorLisp.X86.internSave before.bus.machine.arch).memory := by
    rw [xorMemory,incMemory,subMemory,moveMemory,pushArch]
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments :=
    xorSegments.trans (incSegments.trans (subSegments.trans (moveSegments.trans pushSegments)))
  have highWords (offset : Word) (lower : 65532≤offset.toNat) (upper : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    have original := fullImage_intern_save_high_live_word pre lower upper
    have savedSegments : (SectorLisp.X86.internSave before.bus.machine.arch).segments=before.bus.machine.arch.segments :=
      (SectorLisp.X86.intern_save_registers before.bus.machine.arch).2.2.1
    change SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=_
    simpa only [SectorLisp.X86.loadWord,memory,segments,savedSegments] using original
  have bios := SectorLisp.X86.bios_execution_append
    (SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append pushBios moveBios) subBios) incBios) xorBios
  simp only [List.nil_append] at bios
  exact ⟨final,[pushEvent,moveEvent,subEvent,incEvent,xorEvent],
    .next pushRun (.next moveRun (.next subRun (.next incRun (.next xorRun (.refl _))))),
    SectorLisp.X86.bios_execution_steps bios,bios,searchFound,finalIp,finalPre,search,finalToken,finalSp,saved,finalCx,finalDi,
    (xorRegs .bp (by decide)).trans incCount,stable .dx (by decide) (by decide) (by decide),stable .ax (by decide) (by decide) (by decide),
    words,memory,segments,highWords,finalQueue,finalCursor,((pushReady.trans moveReady).trans subReady).trans (incReady.trans finalReady),finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_preparation_memory_source_events
