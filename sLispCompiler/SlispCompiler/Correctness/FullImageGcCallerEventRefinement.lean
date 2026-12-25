import SlispCompiler.Correctness.FullImageGcCallerEventExecution

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The same four-instruction event witness reaches the recursive collector
with source root/mark values, framed heap/byte views and actual return455.
The initial AX and actual saved-mark word, rather than expected DI/DX or a
successful collector history, provide the source ABI inputs. -/
theorem fullCompile_gc_caller4_staged_event_refinement {text : String} {image : Image}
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
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = SectorLisp.X86.gcCall4 before.bus.machine.arch ∧
      FullImageGcRecursiveEntry image final.bus.machine.arch h mark base base root 455 ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .si = before.bus.machine.arch.regs .cx ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.memory = SectorLisp.X86.write16 before.bus.machine.arch.memory
        (SectorLisp.X86.physical (before.bus.machine.arch.segments .ss) (before.bus.machine.arch.regs .sp)) 455 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 304 ∧
      final.bus.machine.arch.ip = 304 ∧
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
  obtain ⟨final,events,trace,core,arch,world,inputs,queue,cursor,finalIp,returnWord,
    finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,finalUnlocked,finalNmi,
    finalTrap,finalGrant,finalDecision⟩ := fullCompile_gc_caller4_event_execution
      profiles haltProfile waitProfile compiled runtime cs entry fresh next owner platform coherent
      running noReset previousReset boundary idle noAcknowledge decision unlocked noGrant noNmi noIntr noTrap
  have recursive := (fullCompile_gcCall_recursiveEntry compiled heap runtime code data cs ss entry
    rootWord rootBound savedMark stackLower stackUpper).2
  have recursiveFinal : FullImageGcRecursiveEntry image final.bus.machine.arch h mark base base root 455 := by
    rw [arch]; exact recursive
  refine ⟨final,events,trace,core,arch,recursiveFinal,?_,?_,?_,?_,?_,?_,world,inputs,queue,cursor,
    finalIp,returnWord,?_,finalOwner,finalRunning,finalReset,finalBoundary,finalIdle,finalAck,
    finalUnlocked,finalNmi,finalTrap,finalGrant,finalDecision⟩
  · rw [arch,SectorLisp.X86.gc_call_regs]
  · rw [arch,SectorLisp.X86.gc_call_regs]
  · rw [arch,SectorLisp.X86.gc_call_regs]
  · rw [arch,SectorLisp.X86.gc_call_regs]
  · rw [arch,SectorLisp.X86.gc_call_regs]
  · rw [arch,SectorLisp.X86.gc_call_memory before.bus.machine.arch entry]
  · intro offset above upper
    rw [arch]
    exact SectorLisp.X86.gc_call_caller_word entry ss stackUpper above upper

end SlispCompiler.Correctness
