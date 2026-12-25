import SlispCompiler.Correctness.FullImageReadContinuationPatchLoaded
import SlispCompiler.Correctness.FullImageEchoQueueReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual raw288/189 E9 enters native8/12 with the original BP resource view.
The natural fresh/queued input is consumed and true fresh native control returned.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read_continuation_patch_events (opening : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=(if opening then 288 else 189))
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (queue : before.bus.machine.prefetch.bytes=(if opening then [] else [0xe9]))
    (cursor : before.bus.machine.prefetch.nextOffset=(if opening then 288 else 190))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ target final event, lookupLabel image.labels (if opening then 8 else 12)=.ok target ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨target,found,loaded,_⟩ := fullCompile_read_continuation_patch_selection opening compiled pre.runtimeWrites
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.codeSegment
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,cpu,core,arch,regs,memory,segments,flags,resources,words,quiet⟩ :=
    fullImage_native_jump_cache_view_events (!opening) profiles haltProfile waitProfile pre loaded cs fixed
      (by cases opening <;> decide) (by cases opening <;> simpa using entry)
      (by cases opening <;> simpa only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] using queue)
      (by cases opening <;> simpa using cursor)
      (by cases opening <;> simp) platform ready
  have tokenFinal : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [memory,segments];exact tokenRep.bytes i inside
    · rw [memory,segments];exact tokenRep.terminator
  exact ⟨target,final,event,found,run,cpu,core,.cpu cpu (.zero _ world),arch,by rw [arch];rfl,
    regs,memory,segments,flags,resources,tokenFinal,words,quiet,keyboard.memory_frame memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_continuation_patch_events
