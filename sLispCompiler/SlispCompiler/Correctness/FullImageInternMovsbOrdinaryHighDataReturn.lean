import SlispCompiler.Correctness.FullImageInternMovsbSourceEvents
import SlispCompiler.Correctness.FullImageInternNaturalReturnBoundarySourceEvents
import SlispCompiler.Correctness.FullImageInternCopyHighLiveData
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
/- Actual NUL-terminated copy, natural POP queue and caller return form one trace.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_movsb_ordinary_high_data_return
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternSearchResources image semantic before.bus.machine.arch frontier limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+25))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (nonempty : token≠[])
    (source : before.bus.machine.arch.regs .si=BitVec.ofNat 16 scratch)
    (destination : before.bus.machine.arch.regs .di=BitVec.ofNat 16 semantic.finish)
    (count : before.bus.machine.arch.regs .cx=BitVec.ofNat 16 (token.length+1))
    (order : semantic.finish≤scratch) (sourceEnd : scratch+token.length+1<65536)
    (within : semantic.finish+token.length+1≤limit)
    (fields : ∀ symbol car cdr,semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish)
    (queue : before.bus.machine.prefetch.bytes=(if target%2=0 then [0xf3] else []))
    (cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if target%2=0 then 1 else 0))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ (final : InputControl.State Memory) (events : List RunControl.Event),
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageReturnedExecutionPre image (nativeInternAppendedSemantic semantic token) final.bus.machine.arch limit (reserve+4) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .cx=frontier ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+4 ∧
      final.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .dx ∧
      (∀ offset : Word,65532≤offset.toNat → offset.toNat+1<65536 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset) ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 (scratch+token.length+1) ∧
      final.bus.machine.arch.regs .di=BitVec.ofNat 16 (semantic.finish+token.length+1) ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨copied,copyEvents,copyRun,_,_,copyBios,copyArch,returned,copyIp,copyResources,_,copySi,copyDi,_,_,_,copyRegs,copyWords,copyQueue,copyCursor,copyReady,copyKeyboard⟩ :=
    fullCompile_intern_movsb_source_events world profiles haltProfile waitProfile compiled pre keyboard found entry
      tokenRep nonempty source destination count order sourceEnd within fields queue cursor platform ready
  have copySp := copyRegs .sp (by decide) (by decide) (by decide)
  have copiedUpper : (copied.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [copySp];exact upper
  let queued : Bool := decide (target%2=0)
  have naturalQueue : copied.bus.machine.prefetch.bytes=if queued then [0x59] else [] := by
    simpa only [queued,decide_eq_true_eq] using copyQueue
  have naturalCursor : copied.bus.machine.prefetch.nextOffset=copied.bus.machine.arch.ip+(if queued then 1 else 0) := by
    rw [copyCursor,copyIp]
    by_cases even : target%2=0 <;> simp [queued,even,BitVec.ofNat_add_ofNat]
  obtain ⟨final,returnEvents,returnRun,_,returnBios,resources,returnIp,returnCx,returnSp,returnMemory,returnSegments,_,returnRegs,returnWords,returnQuiet,finalKeyboard⟩ :=
    fullCompile_intern_natural_return_boundary_source_events world queued profiles haltProfile waitProfile
      compiled copyResources copyKeyboard returned copyIp copiedUpper naturalQueue naturalCursor platform copyReady.at_final
  have offsetLower : (before.bus.machine.arch.regs .sp).toNat≤(before.bus.machine.arch.regs .sp+2).toNat := by
    have bound := (before.bus.machine.arch.regs .sp).isLt
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have offsetUpper : (before.bus.machine.arch.regs .sp+2).toNat+1<32768 := by
    have bound := (before.bus.machine.arch.regs .sp).isLt
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have finalIp : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) := by
    rw [returnIp,copySp]
    exact copyWords _ offsetLower offsetUpper
  have finalAx := (returnRegs .ax (by decide) (by decide)).trans (copyRegs .ax (by decide) (by decide) (by decide))
  have finalSi := (returnRegs .si (by decide) (by decide)).trans copySi
  have finalDi := (returnRegs .di (by decide) (by decide)).trans copyDi
  have finalSp : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+4 := by rw [returnSp,copySp]
  have finalWords (offset : Word) (lo : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (hi : offset.toNat+1<32768) :=
    (returnWords offset).trans (copyWords offset lo hi)
  have finalBp := (returnRegs .bp (by decide) (by decide)).trans (copyRegs .bp (by decide) (by decide) (by decide))
  have finalDx := (returnRegs .dx (by decide) (by decide)).trans (copyRegs .dx (by decide) (by decide) (by decide))
  have highWords (offset : Word) (lo : 65532≤offset.toNat) (hi : offset.toNat+1<65536) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
    have copiedWord : SectorLisp.X86.loadWord copied.bus.machine.arch .ds offset=SectorLisp.X86.loadWord before.bus.machine.arch .ds offset := by
      rw [copyArch];exact fullImage_intern_copy_high_live_word pre source destination count sourceEnd within lo hi
    simpa only [SectorLisp.X86.loadWord,returnMemory,returnSegments] using copiedWord
  have bios := SectorLisp.X86.bios_execution_append copyBios returnBios
  simp only [List.nil_append] at bios
  exact ⟨final,copyEvents++returnEvents,RunControl.steps_trans copyRun returnRun,SectorLisp.X86.bios_execution_steps bios,
    bios,resources,finalIp,finalAx,returnCx,finalSp,finalBp,finalDx,highWords,finalSi,finalDi,finalWords,
    (copyReady.trans returnQuiet.toNativeReady).fresh returnQuiet.queue returnQuiet.cursor,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_movsb_ordinary_high_data_return
