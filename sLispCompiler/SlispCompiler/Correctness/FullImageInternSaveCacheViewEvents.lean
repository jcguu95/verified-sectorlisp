import SlispCompiler.Correctness.FullImageInternSaveCacheViewResources
import SlispCompiler.Correctness.FullImageInternPreparationEntry
import SlispCompiler.Correctness.FullImageFreshPushCxEvents
import SlispCompiler.Correctness.FullImageNativeSourceLiveMovePopBiosEvents
import SlispCompiler.Correctness.FullImageRegisterPushResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual compiler PUSH CX preserves the original cache VIEW and NUL token.
The returned queue is the genuine speculative89 or empty queue.
Aided by Muse Spark and Codex. -/
theorem fullCompile_intern_save_cache_view_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve childReserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (covered : 2+childReserve≤reserve) (found : lookupLabel image.labels 12=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token) (high : 32768≤scratch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.internSave before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+13) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .cx ∧
      (∀ reg,reg≠.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit childReserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if target%2=0 then [0x89] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+13+(if target%2=0 then 1 else 0)) ∧
      FullImageNativeEventReady before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,pushWindow,moveWindow,_,_,_⟩ := fullCompile_nativeInternPreparationCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative (n : Nat) : target+n-image.layout.codeStart=target-image.layout.codeStart+n := by omega
  have pushLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+12) [0x51] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using pushWindow) pre.nativeCode
  have moveLiteral : NativeSourceLiteralLoaded image before.bus.machine.arch (target+13) [0x89,0xfd] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using moveWindow) pre.nativeCode
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have next := quiet.cursor.trans entry
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x51 := by
    rw [fullImageRetCodeAddress,next,cs]
    simpa only [Nat.add_zero] using pushLiteral 0 0x51 (by decide)
  let final := fullImageFreshPushCxReturned profiles before
  have run := fullImage_fresh_push_cx_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world
    quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have arch : final.bus.machine.arch=SectorLisp.X86.internSave before.bus.machine.arch := rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch]
    exact fullImage_literal_one_runtime_step (target:=target+12)
      (instruction:=.base (.base (.core (.push (.reg .cx))))) (b0:=0x51) (by omega)
      (by simpa [relative] using pushWindow) pre.nativeCode pre.codeSegment entry (by decide) (by intro tail;cases tail <;> rfl)
  have core := fullImage_fresh_push_cx_returned_core profiles before quiet.cursor opcode
  have resources : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit childReserve :=
    fullImage_intern_save_cache_view_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    have h : before.bus.machine.arch.segments .ss=BitVec.ofNat 16 image.layout.segment := pre.stackSegment
    rw [h,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have lower : 514≤(before.bus.machine.arch.regs .sp).toNat := by
    have h : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.room.lower;omega
  have upper : (before.bus.machine.arch.regs .sp).toNat+1<32768 := pre.room.upper
  have tokenFinal : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token :=
    SectorLisp.X86.intern_save_token tokenRep ds ss lower upper (Or.inr (by omega))
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_push_cx_returned_control profiles before
  have flags : final.bus.machine.arch.flags=before.bus.machine.arch.flags := rfl
  have ready : FullImageNativeEventReady before final :=
    ⟨rfl,rfl,owner.trans quiet.owner,running,quiet.noReset,reset.trans quiet.previousReset,phase.trans quiet.boundary,
      idle.trans quiet.idle,ack.trans quiet.acknowledge,unlocked,nmi.trans quiet.noNmi,quiet.noIntr,
      (congrArg (fun f => f.trap) flags).trans quiet.noTrap,
      fullImage_fresh_push_cx_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_fresh_push_cx_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have bound : target+15≤65536 := by
    have size := congrArg List.length moveWindow
    simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at size
    have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound;omega
  have following : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 ((target+12)+1)))=0x89 := by
    rw [cs];simpa only [Nat.add_assoc,Nat.add_zero] using moveLiteral 0 0x89 (by decide)
  have queue := fullImage_native_fresh_single_queue before.bus.machine (target+12) 0x89 fixed (by omega) next following
  have parity : (target+12)%2=target%2 := by omega
  have naturalQueue : final.bus.machine.prefetch.bytes=(if target%2=0 then [0x89] else []) := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_
    simpa only [parity] using queue.1
  have naturalCursor : final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+13+(if target%2=0 then 1 else 0)) := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=_
    simpa only [parity,show (target+12)+1=target+13 by omega] using queue.2
  exact ⟨final,_,run,cpu,core,.cpu cpu (.zero _ world),arch,
    by rw [arch];change before.bus.machine.arch.ip+1=_;rw [entry];simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+12) 1,
    rfl,fullImage_register_push_saved .cx (by decide) _,
    by intro reg other;rw [arch];simp [SectorLisp.X86.internSave,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
      SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,other],
    rfl,flags,resources,tokenFinal,
    fun offset above bounded => fullImage_register_push_caller_word .cx (by decide) ss (by omega) upper above bounded,
    naturalQueue,naturalCursor,ready,
    (keyboard.intern_save ss (by omega))⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_intern_save_cache_view_events
