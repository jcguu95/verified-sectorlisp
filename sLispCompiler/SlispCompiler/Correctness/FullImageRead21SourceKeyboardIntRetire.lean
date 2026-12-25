import SlispCompiler.Correctness.FullImageRead21KeyboardProvenance
import SlispCompiler.Correctness.FullImagePutCharInterruptRetireEvents
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardXchg
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Original label21+2 INT16 retirement from actual fresh/queuedCD; entry is separate.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read21_source_keyboard_int_retire
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 21=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+2))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xcd] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if queued then 1 else 0)))
    (alignment : queued=decide ((target+2)%2=1))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      final=fullImagePutCharInterruptReturned queued profiles (target+2) 0x16 before ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.pending.internal=some 0x16 ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr=.enter (.internal 0x16) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.world=final.bus.machine.arch.memory ∧ final.inputs=before.inputs ∧
      final.phase=.boundary ∧ final.bus.machine.mode=.running ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,echo,actualFound,_,base,whole⟩ := fullCompile_read21_keyboard_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++ relativeBytes echo (target+9)) :=
    NativeSourceLiteralLoaded.of_code base whole pre.nativeCode
  have byte0 := literal 2 0xcd (by simp)
  have byte1 := literal 3 0x16 (by simp)
  rw [←pre.codeSegment] at byte0 byte1
  have bytes : FullImagePutCharInterruptBytes 0x16 before.bus.machine (target+2) :=
    ⟨byte0,by simpa [Nat.add_assoc] using byte1⟩
  have bound : target+9≤65536 := by
    have length := congrArg List.length whole
    simp [relativeBytes,wordBytes] at length
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
    omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have oddQueued : queued=true → (target+2)%2=1 := by intro yes;simpa [yes] using alignment.symm
  let final := fullImagePutCharInterruptReturned queued profiles (target+2) 0x16 before
  have run := fullImage_put_char_interrupt_event_step (immediate := 0x16) queued profiles haltProfile waitProfile bytes fixed (by omega)
    queue cursor oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  obtain ⟨arch,_,regs,segments,memory,ip,worldFrame,inputs⟩ := fullImage_put_char_interrupt_returned_frame profiles queued (target+2) 0x16 before
  obtain ⟨_,running,_,phase,_,_,_,_,_⟩ := fullImage_put_char_interrupt_returned_control profiles queued (target+2) 0x16 before
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := by rw [arch];rfl
  have internal := fullImage_put_char_interrupt_returned_internal profiles queued (target+2) 0x16 before
  have decision := InterruptControl.internal_priority final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr 0x16 internal
  have common := pre.scratch_readonly compiled memory segments
    (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx) (congrArg (fun f : Flags => f.direction) flags)
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+4) := by
    rw [ip,entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+2) 2
  exact ⟨final,_,run,rfl,finalIp,regs,flags,internal,decision,common,tokenPost,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],memory,segments,
    worldFrame.trans memory.symm,inputs,phase.trans ready.boundary,running,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_int_retire
