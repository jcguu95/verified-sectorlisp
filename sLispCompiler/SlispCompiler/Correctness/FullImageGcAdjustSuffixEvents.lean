import SlispCompiler.Correctness.FullImageGcAdjustContinuation
import SlispCompiler.Correctness.FullImageGcReturnMoveEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

structure FullImageGcAdjustSuffixFrame (before final : InputControl.State Memory) : Prop where
  arch : final.bus.machine.arch = SectorLisp.X86.gcAdjust3 before.bus.machine.arch
  regs : ∀ r, r ≠ .ax → r ≠ .sp → final.bus.machine.arch.regs r = before.bus.machine.arch.regs r
  ax : final.bus.machine.arch.regs .ax = (before.bus.machine.arch.regs .ax-before.bus.machine.arch.regs .si)+before.bus.machine.arch.regs .dx
  sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2
  segments : final.bus.machine.arch.segments = before.bus.machine.arch.segments
  memory : final.bus.machine.arch.memory = before.bus.machine.arch.memory
  direction : final.bus.machine.arch.flags.direction = before.bus.machine.arch.flags.direction
  ip : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)
  queue : final.bus.machine.prefetch.bytes = []
  cursor : final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip
  world : final.world = final.bus.machine.arch.memory
  inputs : final.inputs = before.inputs
  callers : ∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset
  owner : final.bus.machine.busOwner = .cpu
  running : final.bus.machine.mode = .running
  noReset : final.inputs.reset = false
  reset : final.previousReset = false
  phase : final.phase = .boundary
  idle : final.bus.cycleActive = false
  ack : final.bus.acknowledge = none
  unlocked : final.bus.machine.locked = false
  nmi : final.bus.machine.pending.nmi = false
  intr : final.inputs.intr = false
  trap : final.bus.machine.arch.flags.trap = false
  grant : BusControl.grantDecision final.bus final.inputs.hold = none
  decision : InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext

/-- Actual SUB/ADD words and RET RAM read share one three-step event/Core witness.
The parent return is read from SS:SP, not supplied as an expected endpoint. -/
theorem fullCompile_gc_adjust_suffix_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 324) (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 324) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (ack : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcAdjustSuffixFrame before final ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch := by
  let one := fullImageGcAdjustReturned false profiles before
  let two := fullImageGcAdjustReturned true profiles one
  let final := fullImageRetFreshReturned profiles two
  have step1 := fullCompile_gc_adjust_event_step false profiles haltProfile waitProfile compiled runtime cs fresh next owner platform coherent running
    noReset previousReset boundary idle ack decision
  have core1 := fullCompile_gc_adjust_returned_core false profiles before compiled runtime cs entry
  have q1 := fullImage_gc_adjust_returned_quiet false profiles before owner noReset previousReset boundary idle ack unlocked noGrant noNmi noIntr noTrap
  have oneCs := (congrFun q1.segments .cs).trans cs
  have oneRuntime : RuntimePatchesLoaded image one.bus.machine.arch := by intro offset byte member;rw [q1.memory];exact runtime offset byte member
  have ip1 : one.bus.machine.arch.ip = 326 := (fullImage_gc_adjust_returned_frame false profiles before).2.2.2.1.trans (by rw [entry];rfl)
  have step2 := fullCompile_gc_adjust_event_step true profiles haltProfile waitProfile compiled oneRuntime oneCs rfl rfl q1.owner platform q1.world q1.running
    q1.noReset q1.reset q1.phase q1.idle q1.ack q1.decision
  have core2 := fullCompile_gc_adjust_returned_core true profiles one compiled oneRuntime oneCs ip1
  have q2 := fullImage_gc_adjust_returned_quiet true profiles one q1.owner q1.noReset q1.reset q1.phase q1.idle q1.ack q1.unlocked q1.grant q1.nmi q1.intr q1.trap
  have ip2 : two.bus.machine.arch.ip = 328 := (fullImage_gc_adjust_returned_frame true profiles one).2.2.2.1.trans (by rw [ip1];rfl)
  have cursor2 : two.bus.machine.prefetch.nextOffset = 328 := rfl
  have opcode : two.bus.machine.arch.memory (fullImageRetCodeAddress two.bus.machine) = 0xc3 := by
    rw [fullImageRetCodeAddress,cursor2,q2.memory,q1.memory,q2.segments,q1.segments,cs]
    exact (fullCompile_gcAdjust_originalWindow compiled runtime) 4 (by decide)
  have step3 := fullImage_ret_fresh_event_step profiles haltProfile waitProfile rfl opcode q2.owner platform q2.world q2.running q2.noReset q2.reset
    q2.phase q2.idle q2.ack q2.decision q2.grant
  have core3 := fullImage_ret_fresh_returned_core profiles two (cursor2.trans ip2.symm) opcode
  have actual1 : one.bus.machine.arch = SectorLisp.X86.gcAdjust1 before.bus.machine.arch := by
    rw [fullImage_gc_adjust_returned_arch,fullImage_gc_adjust_arch];rfl
  have actual2 : two.bus.machine.arch = SectorLisp.X86.gcAdjust2 before.bus.machine.arch := by
    rw [fullImage_gc_adjust_returned_arch,fullImage_gc_adjust_arch,actual1];rfl
  have actual : final.bus.machine.arch = SectorLisp.X86.gcAdjust3 before.bus.machine.arch := by
    change SectorLisp.X86.execute .ret 1 two.bus.machine.arch = _;rw [actual2];rfl
  have ax1 : one.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax-before.bus.machine.arch.regs .si := by rw [actual1];rfl
  have ax2 : two.bus.machine.arch.regs .ax = one.bus.machine.arch.regs .ax+one.bus.machine.arch.regs .dx := by
    rw [fullImage_gc_adjust_returned_arch,fullImage_gc_adjust_arch];rfl
  have segments : final.bus.machine.arch.segments = before.bus.machine.arch.segments := q2.segments.trans q1.segments
  have memory : final.bus.machine.arch.memory = before.bus.machine.arch.memory := q2.memory.trans q1.memory
  have sp2 : two.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp := (q2.regs .sp (by decide)).trans (q1.regs .sp (by decide))
  have returnedIp : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    change SectorLisp.X86.loadWord two.bus.machine.arch .ss (two.bus.machine.arch.regs .sp) = _
    unfold SectorLisp.X86.loadWord;rw [q2.memory,q1.memory,q2.segments,q1.segments,sp2]
  have callers (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [segments,memory]
  have frame : FullImageGcAdjustSuffixFrame before final := {
    arch := actual
    regs := by
      intro r na ns
      have retReg : final.bus.machine.arch.regs r = two.bus.machine.arch.regs r := by
        change (if r = .sp then two.bus.machine.arch.regs .sp+2 else two.bus.machine.arch.regs r) = _;simp [ns]
      exact retReg.trans ((q2.regs r na).trans (q1.regs r na))
    ax := by change two.bus.machine.arch.regs .ax = _;rw [ax2,ax1,q1.regs .dx (by decide)]
    sp := congrArg (fun value : Word => value+2) sp2
    segments := segments,memory := memory,direction := q2.direction.trans q1.direction
    ip := returnedIp,queue := rfl,cursor := rfl,world := rfl,inputs := q2.inputs.trans q1.inputs,callers := callers
    owner := q2.owner,running := rfl,noReset := q2.noReset,reset := q2.reset,phase := q2.phase,idle := q2.idle,ack := q2.ack
    unlocked := rfl,nmi := q2.nmi,intr := q2.intr,trap := q2.trap
    grant := fullImageRetFreshReturned_noGrant profiles two q2.unlocked q2.grant
    decision := fullImageRetFreshReturned_decision profiles two q2.nmi q2.intr q2.trap }
  have rf : RuntimePatchesLoaded image final.bus.machine.arch := by intro offset byte member;rw [memory];exact runtime offset byte member
  have cf : CodeBytesLoaded image final.bus.machine.arch := by intro offset byte member;rw [memory];exact code offset byte member
  have df : DataBytesLoaded image final.bus.machine.arch := by intro offset byte member;rw [memory];exact data offset byte member
  exact ⟨final,_,RunControl.Steps.next step1 (RunControl.Steps.next step2 (RunControl.Steps.next step3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),frame,rf,cf,df⟩

end SlispCompiler.Correctness
