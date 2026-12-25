import SlispCompiler.Correctness.FullImageRead20XchgRuntime
import SlispCompiler.Correctness.FullImageRead20StoreProvenance
import SlispCompiler.Correctness.FullImageResourceEntry
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageNativeNearCallCpuSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual AX/SI exchange at20+25 reaches original21 with SAME source/token/control.
The actual prefetch remains visible. Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_source_keyboard_xchg
    (queued : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {target scratch limit reserve : Nat} {token : List Byte}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (found : lookupLabel image.labels 20=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+25))
    (tokenRep : SectorLisp.X86.TokenPrefixRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x96] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+25+(if queued then 1 else 0)))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      lookupLabel image.labels 21=.ok (target+26) ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=fullImageRead20XchgArch before.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      final.bus.machine.prefetch=(fullImageRead20XchgConsumed queued before.bus.machine).prefetch ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨actual,actualFound,base,whole,nextFound⟩ := fullCompile_read20_store_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have relative : target+24-image.layout.codeStart=target-image.layout.codeStart+24 := by omega
  have literal : NativeSourceLiteralLoaded image before.bus.machine.arch (target+24) [0xaa,0x96] :=
    NativeSourceLiteralLoaded.of_code (by omega) (by simpa [relative] using whole) pre.nativeCode
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x96 := by
    rw [entry,pre.codeSegment];simpa [Nat.add_assoc] using literal 1 0x96 (by decide)
  have opcode : queued=false → before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x96 := by
    intro fresh;unfold fullImageRetCodeAddress;rw [cursor];simpa [fresh,entry] using byte
  let final := fullImageRead20XchgReturned queued profiles before
  have run := fullImage_read20_xchg_event_step queued profiles haltProfile waitProfile queue opcode ready platform
  obtain ⟨arch,prefetch,memory,segments,flags,_,_⟩ := fullImage_read20_xchg_returned_frame queued profiles before
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=150::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _=_
    rw [show before.bus.machine.arch.ip+0=before.bus.machine.arch.ip from BitVec.add_zero _,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.core (.xchgReg .ax .si))),1) := by rw [fetched];rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact ⟨false,by simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩
  have core := SectorLisp.X86.ArchitectureCore.base_step_lift cpu
  have common := pre.scratch_readonly compiled memory segments (by rw [arch];rfl) (by rw [arch];rfl)
    (by rw [arch];rfl) (by rw [arch];rfl) (congrArg (fun f => f.direction) flags)
  have tokenPost : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_⟩
    intro i bound;rw [memory,segments];exact tokenRep.bytes i bound
  have finalIp : final.bus.machine.arch.ip=BitVec.ofNat 16 (target+26) := by
    rw [arch];change before.bus.machine.arch.ip+1=_;rw [entry]
    simpa [Nat.add_assoc] using BitVec.ofNat_add_ofNat (target+25) 1
  exact ⟨final,_,nextFound,run,cpu,core,.cpu cpu (.zero _ world),arch,finalIp,common,tokenPost,
    fun offset => by unfold SectorLisp.X86.loadWord;rw [memory,segments],memory,segments,flags,prefetch,
    fullImage_read20_xchg_returned_ready queued profiles before ready,stub.memory_frame memory,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_source_keyboard_xchg
