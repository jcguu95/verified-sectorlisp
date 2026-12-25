import SlispCompiler.Correctness.FullImageRead21InterruptResources
import SlispCompiler.Correctness.FullImageInterruptReturnQuiet
import SlispCompiler.Correctness.FullImageInterruptFlagsBridge
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Original native INT16 and nine ordered lifecycle events reach the private
keyboard handler with actual saved return words. Aided by Muse Spark and Codex. -/
theorem fullCompile_read21_source_keyboard_interrupt_entry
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
    (high : 32768≤scratch) (covered : 6≤reserve)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xcd] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+2+(if queued then 1 else 0)))
    (alignment : queued=decide ((target+2)%2=1))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      events.length=10 ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.interruptData before.bus.machine.arch 0x16 2 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) ∧
      final.bus.machine.arch.segments .cs=fullImageKeyboardQueueSegment ∧
      final.bus.machine.arch.ip=0 ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-6 ∧
      (∀ reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setMemory before.bus.machine.arch final.bus.machine.arch.memory) limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨retired,event,instruction,identity,_,regs,flags,internal,_,_,_,_,memory,_,coherent,inputs,_,_,_,_⟩ :=
    fullCompile_read21_source_keyboard_int_retire queued world profiles haltProfile waitProfile compiled pre keyboard stub
      found entry tokenRep queue cursor alignment platform ready
  subst retired
  let retired := fullImagePutCharInterruptReturned queued profiles (target+2) 0x16 before
  obtain ⟨arch,_,_,_,_,_,_,_⟩ := fullImage_put_char_interrupt_returned_frame profiles queued (target+2) 0x16 before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ :=
    fullImage_put_char_interrupt_returned_control profiles queued (target+2) 0x16 before
  have retiredArch : retired.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+2) := arch
  have noReset : retired.inputs.reset=false := by rw [inputs];exact ready.noReset
  have noIntr : retired.inputs.intr=false := by rw [inputs];exact ready.noIntr
  have valid : FlagsImage.Encodes retired.bus.machine.arch.flags (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) := by
    rw [flags];exact fullImage_interrupt_flags_canonical _
  have history := FullImageInterruptEntry.trace profiles haltProfile waitProfile noReset (reset.trans ready.previousReset)
    (phase.trans ready.boundary) running (owner.trans ready.owner) platform internal coherent
    (nmi.trans ready.noNmi) (trap.trans ready.noTrap) valid
  let final := FullImageInterruptEntry.atReady retired 0x16 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)
  have finalArch : final.bus.machine.arch=SectorLisp.X86.interruptData before.bus.machine.arch 0x16 2 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags) := by
    change (FullImageInterruptEntry.completed retired.bus.machine.arch 0x16 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)).arch=_
    rw [retiredArch];exact FullImageInterruptEntry.advanced_arch _ _ _ 2
  have retiredGrant : BusControl.grantDecision retired.bus retired.inputs.hold=none := by
    have same : BusControl.grantDecision retired.bus retired.inputs.hold=BusControl.grantDecision before.bus before.inputs.hold := by
      cases queued <;> by_cases even : (target+2)%2=0
      all_goals simp only [retired,fullImagePutCharInterruptReturned,fullImagePutCharInterruptRetired,
        fullImagePutCharInterruptData,fullImagePutCharInterruptConsumed,even,ite_true,Bool.false_eq_true,ite_false]
      all_goals unfold BusControl.grantDecision;rw [ready.unlocked];rfl
    exact same.trans ready.noGrant
  have handlerQuiet : FullImageGcRecursiveEventQuiet retired final :=
    FullImageInterruptEntry.atReady_quiet 0x16 _ noReset (reset.trans ready.previousReset) (owner.trans ready.owner)
      (idle.trans ready.idle) (ack.trans ready.acknowledge) unlocked (nmi.trans ready.noNmi) noIntr retiredGrant
  have quiet : FullImageGcRecursiveEventQuiet before final := {handlerQuiet with inputs:=handlerQuiet.inputs.trans inputs}
  have layout := fullImage_read21_interrupt_layout compiled pre covered
  have targetPair := fullImage_keyboard_queue_interrupt_target keyboard.vector layout.ss (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags)
  obtain ⟨actual,echo,actualFound,_,base,whole⟩ := fullCompile_read21_keyboard_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch target
      ([0x31,0xc0,0xcd,0x16,0x89,0xc5,0xe8] ++ relativeBytes echo (target+9)) :=
    NativeSourceLiteralLoaded.of_code base whole pre.nativeCode
  have byte0 := literal 2 0xcd (by simp)
  have byte1 := literal 3 0x16 (by simp)
  rw [←pre.codeSegment] at byte0 byte1
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 2=[0xcd,0x16] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    rw [BitVec.ofNat_add_ofNat (target+2) 0,BitVec.ofNat_add_ofNat (target+2) 1]
    simp only [Nat.add_zero,byte0,show target+2+1=target+3 by omega,byte1]
    rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0xcd,0x16]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 2)=some (.interrupt 0x16,2) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [finalArch]
    exact ⟨.interrupt 0x16,2,decoded,.interrupt 0x16 2 _ _ (SectorLisp.X86.flags_encode_decode _)⟩
  have finalKeyboard : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
    rw [finalArch];exact keyboard.read21_interrupt layout _
  have finalToken : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    rw [finalArch];exact TokenPrefixRep.read21_interrupt tokenRep layout pre.representation.runtime.evaluation.heap.ds high _
  exact ⟨final,event::FullImageInterruptEntry.events retired.bus.machine.arch 0x16 (SectorLisp.X86.encodeFlags before.bus.machine.arch.flags),
    .next instruction history,rfl,core,finalArch,by rw [finalArch];exact targetPair.1,by rw [finalArch];exact targetPair.2,
    by rw [finalArch];rfl,fun reg apart => by rw [finalArch];exact SectorLisp.X86.interruptData_register_frame _ _ _ _ reg apart,
    by rw [finalArch];exact pre.read21_interrupt_memory compiled covered _,finalToken,
    fun offset above => by rw [finalArch];exact fullImage_read21_interrupt_caller_word layout _ offset above,
    quiet,finalKeyboard.stub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read21_source_keyboard_interrupt_entry
