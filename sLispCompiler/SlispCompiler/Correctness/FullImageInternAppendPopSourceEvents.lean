import SlispCompiler.Correctness.FullImageInternAppendPopPrefetch
import SlispCompiler.Correctness.FullImageInternAppendPopResources
import SlispCompiler.Correctness.FullImageInternSearchPopSourceBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual compiler58 restores atom and exposes the saved frontier for MOVSB.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_append_pop_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat}
    {frontier atom keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before.bus.machine.arch frontier atom limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 32=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+24))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (queue : before.bus.machine.prefetch.bytes=[]) (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+24))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      final=fullImageFreshPopAxReturned profiles before ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+25) ∧
      final.bus.machine.arch.regs .ax=atom ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠.ax → reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit (reserve+2) ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0xf3] else []) ∧
      final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip+(if target%2=0 then 1 else 0) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,error,returned,actualFound,_,_,_,base,_,_,_,_,popWindow,_⟩ := fullCompile_nativeInternAppendCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+24-image.layout.codeStart=target-image.layout.codeStart+24 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+24) [0x58] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using popWindow) pre.projection.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have byte := literal 0 0x58 (by decide)
  rw [←cs] at byte
  have opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x58 := by
    simpa only [Nat.add_zero,entry] using byte
  obtain ⟨event,run,cpu,core,bios,arch,eventReady,_,_⟩ := fullImage_native_pop_ax_event_ready world profiles haltProfile waitProfile opcode queue
    (cursor.trans entry.symm) platform ready
  let final := fullImageFreshPopAxReturned profiles before
  obtain ⟨_,_,sp,_,segments,memory,flags,ip⟩ := fullImage_fresh_pop_ax_returned_frame profiles before
  obtain ⟨resources,ax⟩ := pre.pop_ax_restore upper
  have finalResources : FullImageInternSearchResources image semantic final.bus.machine.arch frontier limit (reserve+2) := by rw [arch];exact resources
  have finalAx : final.bus.machine.arch.regs .ax=atom := by rw [arch];exact ax
  have regs (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) (notSp : reg≠.sp) : final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg := by
    rw [arch];simp [SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notAx,notSp]
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  obtain ⟨naturalQueue,naturalCursor,_⟩ := fullCompile_intern_append_pop_prefetch profiles compiled pre.projection.nativeCode cs found entry cursor
  have parity : (target+24)%2=target%2 := by simp [Nat.add_mod]
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+25) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+24) 1
  exact ⟨final,event,rfl,run,cpu,core,bios,finalIp,finalAx,sp,regs,memory,segments,flags,finalResources,tokenPost,words,
    by simpa only [parity] using naturalQueue,by simpa only [parity] using naturalCursor,eventReady,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_append_pop_source_events
