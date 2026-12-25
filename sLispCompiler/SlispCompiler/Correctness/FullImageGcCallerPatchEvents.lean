import SlispCompiler.Correctness.FullImageGcPatchEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The actual caller and compiler-resolved raw304 jump share one five-step
witness. The jump retains the CALL-created455 and every heap/byte/stack frame,
then supplies the generated label7 guard with a fresh queue. -/
theorem fullCompile_gc_caller_patch5_staged_event_refinement {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 448)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 448)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    {h : Heap} {mark base : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base base)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (rootWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodeCell mark)
    (stackLower : 4096 ≤ (before.bus.machine.arch.regs .sp).toNat)
    (stackUpper : (before.bus.machine.arch.regs .sp).toNat+1 < 32768) :
    ∃ target final events,
      lookupLabel image.labels 7 = .ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = fullImageGcPatchAfter (SectorLisp.X86.gcCall4 before.bus.machine.arch) target ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base base ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧
      CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .si = before.bus.machine.arch.regs .cx ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = SectorLisp.X86.write16 before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp)) 455 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 target ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 455 ∧
      (∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
        offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
          SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧
      final.previousReset = false ∧ final.phase = .boundary ∧ final.bus.cycleActive = false ∧
      final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧
      final.bus.machine.pending.nmi = false ∧ final.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending
        final.bus.machine.recognition final.inputs.intr = .executeNext := by
  obtain ⟨middle,events,trace,core,arch,recursive,dx,si,di,ax,sp,memory,world,inputs,queue,cursor,
    middleIp,returnWord,callerWords,middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,
    middleAck,middleUnlocked,middleNmi,middleTrap,middleGrant,middleDecision⟩ :=
      fullCompile_gc_caller4_staged_event_refinement profiles haltProfile waitProfile compiled runtime cs
        entry fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge
        decision unlocked noGrant noNmi noIntr noTrap heap code data ss rootWord rootBound savedMark stackLower stackUpper
  obtain ⟨runtimeBuilt,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem
    (offset := 304) (length := 4) (label := 7) built (by simp)
  let final := fullImageGcPatchReturned profiles target middle
  have middleCs : middle.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := recursive.codeSegment
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  have jump := fullCompile_gc_patch_event_step (before := middle) profiles haltProfile waitProfile
    compiled recursive.runtimeWrites middleCs found queue cursor middleOwner platform world middleRunning
    reset middleReset middleBoundary middleIdle middleAck middleDecision
  have jumpCore := fullCompile_gc_patch_returned_core profiles middle compiled recursive.runtimeWrites middleCs found middleIp
  have finalArch : final.bus.machine.arch = fullImageGcPatchAfter (SectorLisp.X86.gcCall4 before.bus.machine.arch) target := by
    change fullImageGcPatchAfter middle.bus.machine.arch target = _
    rw [arch]
  have staged : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base base :=
    SectorLisp.X86.stagedHeap_frame recursive.staged rfl rfl rfl
  have finalIp := fullImageGc_patch_returned_ip profiles target middle middleIp
  have finalGrant := fullImageGcPatchReturned_noGrant profiles target middle middleUnlocked middleGrant
  have finalDecision := fullImageGcPatchReturned_decision profiles target middle middleNmi intr middleTrap
  obtain ⟨finalQueue,finalCursor,ipEquation,regsEquation,segmentsEquation,memoryEquation,
    flagsEquation,worldEquation,inputsEquation⟩ := fullImageGc_patch_returned_frame profiles target middle
  obtain ⟨ownerEquation,finalRunning,resetEquation,boundaryEquation,idleEquation,ackEquation,
    finalUnlocked,nmiEquation⟩ := fullImageGc_patch_returned_control profiles target middle
  have runtimeFinal : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member
    rw [memoryEquation]
    exact recursive.runtimeWrites offset byte member
  have codeFinal : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member
    rw [memoryEquation]
    exact recursive.nativeCode offset byte member
  have dataFinal : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member
    rw [memoryEquation]
    exact recursive.dataBytes offset byte member
  have dxFinal : final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [regsEquation]; exact dx
  have siFinal : final.bus.machine.arch.regs .si = before.bus.machine.arch.regs .cx := by rw [regsEquation]; exact si
  have diFinal : final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax := by rw [regsEquation]; exact di
  have axFinal : final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di := by rw [regsEquation]; exact ax
  have spFinal : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := by rw [regsEquation]; exact sp
  have returnFinal : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = 455 :=
    (fullImageGc_patch_returned_return_word profiles target middle).trans returnWord
  have callersFinal : ∀ offset : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ offset.toNat →
      offset.toNat+1 < 32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    intro offset above upper
    exact (fullImageGc_patch_returned_stack_word profiles target middle offset).trans (callerWords offset above upper)
  exact ⟨target,final,_,found,RunControl.steps_trans trace (RunControl.Steps.next jump (.refl _)),
    fullImageGcArchitectureCore_steps_trans core (.succ jumpCore (.zero _)),finalArch,staged,
    runtimeFinal,codeFinal,dataFinal,dxFinal,siFinal,diFinal,axFinal,spFinal,memoryEquation.trans memory,
    worldEquation.trans memoryEquation.symm,inputsEquation.trans inputs,finalQueue,
    finalCursor.trans (ipEquation.symm.trans finalIp),finalIp,returnFinal,callersFinal,
    ownerEquation.trans middleOwner,finalRunning,resetEquation.trans middleReset,boundaryEquation.trans middleBoundary,
    idleEquation.trans middleIdle,ackEquation.trans middleAck,finalUnlocked,nmiEquation.trans middleNmi,
    (congrArg (fun flags => flags.trap) flagsEquation).trans middleTrap,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
