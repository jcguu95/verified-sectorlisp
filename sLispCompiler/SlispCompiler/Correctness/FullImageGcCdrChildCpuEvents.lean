import SlispCompiler.Correctness.FullImageGcCdrPopCpuEvents
import SlispCompiler.Correctness.FullImageGcCdrPushCpuEvents
import SlispCompiler.Correctness.FullImageGcCdrCallEvents
import SlispCompiler.Correctness.FullImageGcFreshChildFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual POP315→PUSH316→CALL317 creates the second recursive entry.
The source cdr comes from the owned saved word; the mapped car comes from
original AX. No successful child or parent execution history is assumed. -/
theorem fullCompile_gc_cdr_child_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 315)
    {h : Heap} {mark base nextCell fuel : Nat} {cdr : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
    (savedCdr : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodePtr cdr)
    (rootBound : SectorLisp.X86.PtrInHeap base cdr)
    (markWord : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (ss : before.bus.machine.arch.segments .ss = 0x7c0)
    (bx : before.bus.machine.arch.regs .bx = 2)
    (si : before.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base)
    (direction : before.bus.machine.arch.flags.direction = false)
    (budget : 16416+4*fuel+2 ≤ (before.bus.machine.arch.regs .sp).toNat)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3 < 32768)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 315)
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
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEntry image final.bus.machine.arch h mark base nextCell cdr 320 ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveStackBudget fuel final.bus.machine.arch ∧
      final.bus.machine.arch.regs .bx = 2 ∧ final.bus.machine.arch.regs .si = SectorLisp.X86.encodeCell base ∧
      final.bus.machine.arch.flags.direction = false ∧ final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = before.bus.machine.arch.regs .ax ∧
      (∀ caller : Word, (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat → caller.toNat+1 < 32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 304 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final.bus.machine.arch = SectorLisp.X86.gcCdr3 before.bus.machine.arch := by
  obtain ⟨popped,popEvent,popStep,popCore,popHeap,popRuntime,popCode,popData,popDi,popAx,popSp,popSegments,
    popFlags,popMemory,popIp,popQueue,popCursor,popWorld,popInputs,popCallers,popOwner,popRunning,popReset,
    popBoundary,popIdle,popAck,popUnlocked,popNmi,popTrap,popGrant,popDecision,popEq⟩ :=
      fullCompile_gc_cdr_pop_cpu_event_execution profiles haltProfile waitProfile compiled runtime code data cs entry heap
        fresh next owner platform coherent running noReset previousReset boundary idle noAcknowledge decision
        unlocked noGrant noNmi noIntr noTrap
  subst popped
  let popped := fullImageFreshPopDiReturned profiles before
  have offset : popped.bus.machine.arch.regs .sp-2 = before.bus.machine.arch.regs .sp :=
    BitVec.add_sub_cancel _ _
  have pushLayout : FullImageDataStackWordLayout popped.bus.machine.arch (popped.bus.machine.arch.regs .sp-2) := by
    refine ⟨heap.ds,ss,?_,?_⟩
    · rw [offset]; omega
    · rw [offset]; omega
  have pushFloor : 4096 ≤ (popped.bus.machine.arch.regs .sp-2).toNat := by rw [offset]; omega
  have popIntr : popped.inputs.intr = false := noIntr
  obtain ⟨pushed,pushEvent,pushStep,pushCore,pushHeap,pushRuntime,pushCode,pushData,pushDi,pushAx,pushSp,pushSegments,
    pushFlags,pushMemory,pushSaved,pushIp,pushQueue,pushCursor,pushWorld,pushInputs,pushOwner,pushRunning,pushReset,
    pushBoundary,pushIdle,pushAck,pushUnlocked,pushNmi,pushTrap,pushGrant,pushDecision,pushEq⟩ :=
      fullCompile_gc_cdr_push_cpu_event_execution profiles haltProfile waitProfile compiled popRuntime popCode popData cs popIp popHeap
        pushLayout pushFloor popQueue popCursor popOwner platform popWorld popRunning noReset popReset popBoundary popIdle popAck
        popDecision popUnlocked popGrant popNmi popIntr popTrap
  subst pushed
  let pushed := fullImageFreshPushAxReturned profiles popped
  let final := fullImageGcCdrCallReturned profiles pushed
  have pushedSp : pushed.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := offset
  have spNat := SectorLisp.X86.word_decrement_toNat (before.bus.machine.arch.regs .sp) 2 (by omega)
  have callLayout : FullImageDataStackWordLayout pushed.bus.machine.arch (pushed.bus.machine.arch.regs .sp-2) := by
    refine ⟨heap.ds,ss,?_,?_⟩
    · rw [pushedSp]; change 512 ≤ (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat
      rw [spNat]; omega
    · rw [pushedSp]; change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat+1 < 32768
      rw [spNat]; omega
  have callFloor : 4096 ≤ (pushed.bus.machine.arch.regs .sp-2).toNat := by
    rw [pushedSp]; change 4096 ≤ (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat
    rw [spNat]; omega
  have callStep := fullCompile_gc_cdr_call_event_step profiles haltProfile waitProfile compiled pushRuntime cs pushQueue pushCursor
    pushOwner platform pushWorld pushRunning noReset pushReset pushBoundary pushIdle pushAck pushDecision pushGrant
  have callCore := fullCompile_gc_cdr_call_returned_core profiles pushed compiled pushRuntime cs pushIp
  have callCpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_cdr_call_cpu compiled pushRuntime cs pushIp) callCore
  have childEntry := fullCompile_gc_cdr_call_recursive_entry profiles pushed compiled pushRuntime pushCode pushData cs pushIp pushHeap
    (pushDi.trans (popDi.trans savedCdr)) rootBound markWord callLayout callFloor
  have childData := (fullCompile_gc_cdr_call_returned_byte_views profiles pushed compiled pushRuntime pushCode pushData callLayout callFloor).2.2
  have childSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 := congrArg (fun v : Word => v-2) pushedSp
  have childBudget : FullImageGcRecursiveStackBudget fuel final.bus.machine.arch := by
    change 16416+4*fuel ≤ (final.bus.machine.arch.regs .sp).toNat
    rw [childSp]; change 16416+4*fuel ≤ (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat
    rw [spNat]; omega
  have callFrame (caller : Word) (above : (before.bus.machine.arch.regs .sp).toNat ≤ caller.toNat)
      (below : caller.toNat+1 < 32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord pushed.bus.machine.arch .ss caller := by
    have frame := fullImageDataStack_upper_word callLayout (value := pushed.bus.machine.arch.ip+3)
      (caller := caller) (by rw [pushedSp]; change (before.bus.machine.arch.regs .sp-BitVec.ofNat 16 2).toNat+1 < caller.toNat; rw [spNat]; omega) below
    exact frame
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp+2) = before.bus.machine.arch.regs .ax := by
    have cancel : before.bus.machine.arch.regs .sp-2+2 = before.bus.machine.arch.regs .sp := BitVec.sub_add_cancel _ _
    rw [childSp,cancel,callFrame _ (Nat.le_refl _) (by omega)]
    have kept := pushSaved.trans popAx
    change SectorLisp.X86.loadWord pushed.bus.machine.arch .ss (pushed.bus.machine.arch.regs .sp) =
      before.bus.machine.arch.regs .ax at kept
    rw [pushedSp] at kept
    exact kept
  have callers (caller : Word) (above : (before.bus.machine.arch.regs .sp).toNat+2 ≤ caller.toNat)
      (below : caller.toNat+1 < 32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller := by
    rw [callFrame caller (by omega) below]
    have frame := fullImageDataStack_upper_word pushLayout (value := popped.bus.machine.arch.regs .ax)
      (caller := caller) (by rw [offset]; omega) below
    exact frame.trans (popCallers caller)
  have grant := fullImageGcCdrCallReturned_noGrant profiles pushed pushUnlocked pushGrant
  have finalDecision := fullImageGcCdrCallReturned_decision profiles pushed pushNmi noIntr pushTrap
  exact ⟨final,_,RunControl.Steps.next popStep (RunControl.Steps.next pushStep (RunControl.Steps.next callStep (.refl _))),
    .succ popCore (.succ pushCore (.succ callCpu (.zero _))),childEntry,childData,childBudget,bx,si,direction,childSp,rfl,saved,callers,rfl,
    (fullImageGc_cdr_call_returned_entry profiles pushed pushIp).2.1,rfl,rfl,owner,rfl,previousReset,boundary,idle,
    noAcknowledge,rfl,noNmi,noTrap,grant,finalDecision,rfl⟩

end SlispCompiler.Correctness
