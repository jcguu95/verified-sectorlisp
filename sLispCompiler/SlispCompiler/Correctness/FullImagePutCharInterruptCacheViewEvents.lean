import SlispCompiler.Correctness.FullImagePutCharInterruptReturnEvents
import SlispCompiler.Correctness.FullImagePutCharTeletypeCacheView
/- Genuine PutChar resources independent of the changing DX role.
aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_put_char_interrupt_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {cache : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (loaded : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=151) (function : SectorLisp.X86.readByteReg before.bus.machine.arch .ah=14)
    (covered : 6≤reserve) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before)
    (queue : before.bus.machine.prefetch.bytes=[0xcd]) (cursor : before.bus.machine.prefetch.nextOffset=152) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=11 ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 2 before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++[SectorLisp.X86.teletypeRequest before.bus.machine.arch]}
        [.teletype (SectorLisp.X86.teletypeRequest before.bus.machine.arch)] ∧
      final.bus.machine.arch=fullImageTeletypeReturned before.bus.machine.arch ∧
      final.bus.machine.arch.ip=153 ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      FullImageScratchFrame before.bus.machine.arch final.bus.machine.arch 6 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch := by
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have window := fullCompile_print_body_originalWindow (offset:=151) (length:=2) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have bytes : FullImagePutCharInterruptBytes 16 before.bus.machine 151 := by
    constructor
    · rw [cs];exact (window 0 (by decide)).trans (by decide)
    · rw [cs];exact (window 1 (by decide)).trans (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  let retired := fullImagePutCharInterruptReturned true profiles 151 16 before
  have instruction := fullImage_put_char_interrupt_event_step true profiles haltProfile waitProfile bytes fixed (by decide)
    queue cursor (by simp) ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  obtain ⟨arch,prefetch,regs,segments,memory,ip,coherent,inputs⟩ := fullImage_put_char_interrupt_returned_frame profiles true 151 16 before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_put_char_interrupt_returned_control profiles true 151 16 before
  have retiredArch : retired.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2) := arch
  have flags : retired.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [retiredArch];rfl
  have noReset : retired.inputs.reset=false := by rw [inputs];exact ready.noReset
  have noIntr : retired.inputs.intr=false := by rw [inputs];exact ready.noIntr
  have valid : FlagsImage.Encodes retired.bus.machine.arch.flags (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) := by
    rw [flags];exact fullImage_interrupt_flags_canonical _
  have internal := fullImage_put_char_interrupt_returned_internal profiles true 151 16 before
  have history := FullImageInterruptEntry.trace profiles haltProfile waitProfile noReset (reset.trans ready.previousReset)
    (phase.trans ready.boundary) running (owner.trans ready.owner) platform internal (coherent.trans memory.symm)
    (nmi.trans ready.noNmi) (trap.trans ready.noTrap) valid
  let handler := FullImageInterruptEntry.atReady retired 16 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)
  have handlerArch : handler.bus.machine.arch=SectorLisp.X86.interruptData before.bus.machine.arch 16 2 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) := by
    change (FullImageInterruptEntry.completed retired.bus.machine.arch 16 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)).arch=_
    rw [retiredArch];exact FullImageInterruptEntry.advanced_arch _ _ _ 2
  have retiredGrant : BusControl.grantDecision retired.bus retired.inputs.hold=none := by
    have same : BusControl.grantDecision retired.bus retired.inputs.hold=BusControl.grantDecision before.bus before.inputs.hold := by
      unfold BusControl.grantDecision;rw [ready.unlocked];rfl
    exact same.trans ready.noGrant
  have handlerQuiet : FullImageGcRecursiveEventQuiet retired handler :=
    FullImageInterruptEntry.atReady_quiet 16 _ noReset (reset.trans ready.previousReset) (owner.trans ready.owner) (idle.trans ready.idle)
      (ack.trans ready.acknowledge) unlocked (nmi.trans ready.noNmi) noIntr retiredGrant
  have selfQuiet : FullImageGcRecursiveEventQuiet handler handler := {handlerQuiet with inputs:=rfl}
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    change (SectorLisp.X86.setReg before.bus.machine.arch .bp cache).segments .ss=0x7c0
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have layout : SectorLisp.X86.InterruptLayout before.bus.machine.arch := ⟨ss,by have lower : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.room.lower;omega,pre.room.upper⟩
  have stubEntered := fullImage_teletype_stub_interrupt loaded layout 16 2 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)
  have handlerStub : FullImageTeletypeStubLoaded handler.bus.machine.arch := by rw [handlerArch];exact stubEntered
  obtain ⟨handlerCS,handlerIP,decoded⟩ := fullImage_teletype_stub_entered loaded layout (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)
  have opcode : handler.bus.machine.arch.memory (fullImageRetCodeAddress handler.bus.machine)=0xcf := by
    change handler.bus.machine.arch.memory (SectorLisp.X86.physical (handler.bus.machine.arch.segments .cs) handler.bus.machine.prefetch.nextOffset)=0xcf
    rw [handlerQuiet.cursor,handlerArch,handlerCS,handlerIP];exact stubEntered.stub
  have returned := FullImageIret.event_step profiles haltProfile waitProfile platform selfQuiet opcode
  let final := FullImageIret.returned profiles handler
  have finalArch : final.bus.machine.arch=fullImageTeletypeReturned before.bus.machine.arch := by
    rw [(FullImageIret.returned_frame profiles handler).1,handlerArch];rfl
  obtain ⟨architecture,bios,returnIP,returnRegs,returnSegments,returnFlags,common,loadedData,stubFinal,callers⟩ :=
    fullCompile_put_char_teletype_stub_bios_cache_view world compiled pre loaded entry function covered
  have restoredTrap : (SectorLisp.X86.iretData handler.bus.machine.arch).flags.trap=false := by
    rw [handlerArch];exact (congrArg (fun flags : Flags => flags.trap) returnFlags).trans ready.noTrap
  have quietFinal := FullImageIret.returned_quiet profiles selfQuiet restoredTrap
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    {quietFinal with inputs:=quietFinal.inputs.trans (handlerQuiet.inputs.trans inputs)}
  have trace : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
      ((.ordinary (.instruction (fullImagePutCharInterruptEvents true before.bus.machine 151) [] [] before.inputs)) ::
       (FullImageInterruptEntry.events retired.bus.machine.arch 16 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) ++
       [.ordinary (.instruction (fullImageFreshByteEvents true handler.bus.machine 0xcf)
        (fullImageGcReadEpochEvents (FullImageIret.beats handler.bus.machine.arch)) (FullImageIret.beats handler.bus.machine.arch) handler.inputs)])) (.ordinary final) :=
    .next instruction (RunControl.steps_trans history (.next returned (.refl _)))
  refine ⟨final,_,trace,rfl,?_,?_,finalArch,?_,?_,?_,?_,?_,?_,?_,quiet,(by rw [finalArch];exact stubFinal)⟩
  · rw [finalArch];exact architecture
  · rw [finalArch];exact bios
  · rw [finalArch];exact returnIP
  · rw [finalArch];exact returnRegs
  · rw [finalArch];exact returnSegments
  · rw [finalArch];exact returnFlags
  · rw [finalArch];exact common
  · rw [finalArch];exact loadedData
  · rw [finalArch];exact callers


end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_put_char_interrupt_cache_view_events
