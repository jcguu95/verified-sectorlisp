import SlispCompiler.Correctness.FullImageReadContinuationPatchEvents
import SlispCompiler.Correctness.FullImageReadContinuationNaturalQueue
import SlispCompiler.Correctness.FullImageReadDispatchCacheViewEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual CMP/JE and selected E9 reach native8/12 in three control steps.
The non-taken E9 queue is derived from real compiler bytes and sampled RAM.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read_dispatch_native_entry_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {scratch limit reserve : Nat} {token : List Byte}
    {cache keyboardCursor : Word} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=185)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ (target : Nat) (compared dispatched final : InputControl.State Memory) (events : List RunControl.Event),
      lookupLabel image.labels (if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then 8 else 12)=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧ events.length=3 ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      compared.bus.machine.arch=SectorLisp.X86.getObjectCompare before.bus.machine.arch ∧
      dispatched.bus.machine.arch=SectorLisp.X86.getObjectDispatch before.bus.machine.arch ∧
      dispatched.bus.machine.arch.ip=(if SectorLisp.X86.readByteReg before.bus.machine.arch .al=40 then 288 else 189) ∧
      SectorLisp.X86.GetObjectDispatchPost before.bus.machine.arch dispatched.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp dispatched.bus.machine.arch (BitVec.ofNat 16 target) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨compared,dispatched,dispatchEvents,dispatchRun,dispatchLength,dispatchCore,dispatchBios,cmpArch,dispatchArch,
    dispatchIP,post,dispatchPre,dispatchToken,dispatchWords,dispatchPrefetch,dispatchReady,dispatchKeyboard⟩ :=
    fullCompile_read_dispatch_cache_view_events world profiles haltProfile waitProfile compiled pre keyboard entry tokenRep platform quiet
  let opening := decide (SectorLisp.X86.readByteReg before.bus.machine.arch .al=40)
  obtain ⟨_,_,_,opcode⟩ := fullCompile_read_continuation_patch_selection opening compiled dispatchPre.runtimeWrites
  have comparedCS : compared.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := by
    rw [cmpArch];exact pre.codeSegment
  have fixed : compared.bus.machine.arch.segments .cs=0x2000 := by
    rw [comparedCS,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have comparedMemory : compared.bus.machine.arch.memory=dispatched.bus.machine.arch.memory := by
    rw [post.memory,cmpArch];rfl
  have natural : dispatched.bus.machine.prefetch.bytes=(if opening then [] else [0xe9]) ∧
      dispatched.bus.machine.prefetch.nextOffset=(if opening then 288 else 190) := by
    by_cases char : SectorLisp.X86.readByteReg before.bus.machine.arch .al=40
    · have chosen : opening=true := by simp only [opening,char,decide_true]
      have p : dispatched.bus.machine.prefetch={bytes:=[],nextOffset:=288} := by
        simpa only [char,↓reduceIte] using dispatchPrefetch
      rw [p];simp [chosen]
    · have chosen : opening=false := by simp only [opening,char,decide_false]
      have currentOpcode : compared.bus.machine.arch.memory (SectorLisp.X86.physical (compared.bus.machine.arch.segments .cs) 189)=0xe9 := by
        rw [comparedCS,comparedMemory]
        simpa only [SectorLisp.X86.setReg,chosen,Bool.false_eq_true,↓reduceIte] using opcode
      have consumed := fullImage_read_dispatch_intern_consumed_queue compared.bus.machine fixed currentOpcode
      have p : dispatched.bus.machine.prefetch=(fullImageShortBranchConsumed true compared.bus.machine 187).prefetch := by
        simpa only [char,↓reduceIte] using dispatchPrefetch
      rw [p];simp only [chosen,Bool.false_eq_true,↓reduceIte];exact consumed
  have rawEntry : dispatched.bus.machine.arch.ip=(if opening then 288 else 189) := by
    simpa only [opening,decide_eq_true_eq] using dispatchIP
  obtain ⟨target,final,patchEvent,found,patchRun,patchCpu,patchCore,patchBios,patchArch,finalIP,regs,memory,segments,flags,
    finalPre,finalToken,words,finalQuiet,finalKeyboard⟩ :=
    fullCompile_read_continuation_patch_events opening world profiles haltProfile waitProfile compiled dispatchPre dispatchKeyboard rawEntry
      dispatchToken natural.1 natural.2 platform {dispatchReady with inputs:=rfl}
  exact ⟨target,compared,dispatched,final,dispatchEvents++[patchEvent],
    by simpa only [opening,decide_eq_true_eq] using found,
    RunControl.steps_trans dispatchRun (.next patchRun (.refl _)),by simp only [List.length_append,dispatchLength,List.length_singleton],
    fullImageGcArchitectureCore_steps_trans dispatchCore (.succ patchCore (.zero _)),
    SectorLisp.X86.bios_execution_append dispatchBios patchBios,cmpArch,dispatchArch,dispatchIP,post,patchArch,finalIP,
    regs.trans post.registers,memory.trans post.memory,segments.trans post.segments,finalPre,finalToken,
    fun offset => (words offset).trans (dispatchWords offset),
    {finalQuiet with inputs:=finalQuiet.inputs.trans dispatchReady.inputs},finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read_dispatch_native_entry_events
