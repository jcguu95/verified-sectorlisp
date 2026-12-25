import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageConsLeaContinuation
import SlispCompiler.Correctness.FullImageXchgQueuedContinuation
import SlispCompiler.Correctness.FullImageGcReturnMoveEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual LEA246 retains97 for queued XCHG249; RET250 reads the real return slot. -/
theorem fullCompile_cons_tail_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 246) (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 246) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch = consTail250After (consTail249After (consTail246After before.bus.machine.arch)) ∧
      final.bus.machine.arch.regs .cx = before.bus.machine.arch.regs .di+4 ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
      (∀ r, r ≠ .ax → r ≠ .cx → r ≠ .di → r ≠ .sp → final.bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧ final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext := by
  let one := fullImageConsLeaReturned profiles before
  let two := fullImageGcCallerXchgReturned profiles one
  let final := fullImageRetFreshReturned profiles two
  have step1 := fullCompile_cons_lea_event_step profiles haltProfile waitProfile compiled runtime cs fresh next owner platform coherent running
    noReset previousReset boundary idle noAcknowledge decision
  have core1 := fullCompile_cons_lea_returned_cpu profiles before compiled runtime cs entry
  obtain ⟨cx,regs,segments,memory,flags,ip,queue,cursor,world,inputs⟩ := fullImage_cons_lea_returned_frame profiles before
  have quiet := fullImage_cons_lea_returned_quiet profiles before owner noReset previousReset boundary idle noAcknowledge unlocked noGrant noNmi noIntr noTrap
  have ip1 : one.bus.machine.arch.ip = 249 := ip.trans (by rw [entry];rfl)
  have cs1 := (congrFun segments .cs).trans cs
  have window := fullCompile_consTail_originalWindow compiled runtime
  have runtime1 : RuntimePatchesLoaded image one.bus.machine.arch := by intro offset byte member;rw [memory];exact runtime offset byte member
  have window1 : RuntimeOriginalWindowLoaded image one.bus.machine.arch 249 1 := by
    intro i inside
    have zero : i=0 := by omega
    subst i
    simpa using (fullCompile_consTail_originalWindow compiled runtime1) 3 (by decide)
  have step2 := fullImageGc_caller_xchg_event_step profiles haltProfile waitProfile queue platform quiet.world quiet.running quiet.noReset quiet.reset quiet.phase quiet.idle quiet.ack quiet.decision
  have core2 : SectorLisp.X86.RuntimeCore.Step one.bus.machine.arch two.bus.machine.arch :=
    fullImageConsOriginal_cpu_step (instruction := .xchgReg .ax .di) (length := 1) window1 cs1 ip1 (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have grant2 := fullImage_xchg_queued_returned_noGrant profiles one quiet.unlocked quiet.grant
  have decision2 := fullImage_xchg_queued_returned_decision profiles one quiet.nmi quiet.intr quiet.trap
  obtain ⟨_,_,ax2,di2,segments2,memory2,flags2,ip2⟩ := fullImageGc_caller_xchg_returned_frame profiles one
  obtain ⟨owner2,run2,reset2,phase2,idle2,ack2,lock2,nmi2⟩ := fullImage_xchg_queued_returned_control profiles one
  have fresh2 : two.bus.machine.prefetch.bytes = [] := rfl
  have cursor2 : two.bus.machine.prefetch.nextOffset = 250 := cursor
  have ip2' : two.bus.machine.arch.ip = 250 := ip2.trans (by rw [ip1];rfl)
  have opcode : two.bus.machine.arch.memory (fullImageRetCodeAddress two.bus.machine) = 0xc3 := by
    rw [fullImageRetCodeAddress,cursor2,memory2,memory,segments2,segments,cs];exact window 4 (by decide)
  have step3 := fullImage_ret_fresh_event_step profiles haltProfile waitProfile fresh2 opcode (owner2.trans quiet.owner) platform
    (show two.world = two.bus.machine.arch.memory from rfl) run2 quiet.noReset (reset2.trans quiet.reset) (phase2.trans quiet.phase)
    (idle2.trans quiet.idle) (ack2.trans quiet.ack) decision2 grant2
  have core3 := fullImageCons_ret_fresh_returned_cpu profiles two (cursor2.trans ip2'.symm) opcode
  have trap2 : two.bus.machine.arch.flags.trap = false := (congrArg SectorLisp.X86.Flags.trap flags2).trans quiet.trap
  have finalGrant := fullImageRetFreshReturned_noGrant profiles two lock2 grant2
  have finalDecision := fullImageRetFreshReturned_decision profiles two (nmi2.trans quiet.nmi) quiet.intr trap2
  have finalCx : final.bus.machine.arch.regs .cx = before.bus.machine.arch.regs .di+4 := cx
  have finalAx : final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di := ax2.trans (regs .di (by decide))
  have finalDi : final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax := di2.trans quiet.ax
  have finalSp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 := congrArg (fun value : Word => value+2) quiet.sp
  have frameRegs (r : SectorLisp.X86.Reg) (notAx : r ≠ .ax) (notCx : r ≠ .cx) (notDi : r ≠ .di) (notSp : r ≠ .sp) :
      final.bus.machine.arch.regs r = before.bus.machine.arch.regs r := by
    cases r <;> first | exact False.elim (notAx rfl) | exact False.elim (notCx rfl) | exact False.elim (notDi rfl) | exact False.elim (notSp rfl) | rfl
  have finalIp : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    change SectorLisp.X86.loadWord one.bus.machine.arch .ss (one.bus.machine.arch.regs .sp) = _
    unfold SectorLisp.X86.loadWord
    rw [memory,segments,quiet.sp]
  have finalStack (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    change SectorLisp.X86.loadWord one.bus.machine.arch .ss offset = _
    unfold SectorLisp.X86.loadWord
    rw [memory,segments]
  have rf : RuntimePatchesLoaded image final.bus.machine.arch := by intro offset byte member;change one.bus.machine.arch.memory _ = byte;rw [memory];exact runtime offset byte member
  have cf : CodeBytesLoaded image final.bus.machine.arch := by intro offset byte member;change one.bus.machine.arch.memory _ = byte;rw [memory];exact code offset byte member
  have df : DataBytesLoaded image final.bus.machine.arch := by intro offset byte member;change one.bus.machine.arch.memory _ = byte;rw [memory];exact data offset byte member
  exact ⟨final,_,RunControl.Steps.next step1 (RunControl.Steps.next step2 (RunControl.Steps.next step3 (.refl _))),
    .succ core1 (.succ core2 (.succ core3 (.zero _))),rfl,finalCx,finalAx,finalDi,finalSp,frameRegs,segments,flags,memory,rf,cf,df,rfl,inputs,finalIp,rfl,rfl,finalStack,
    owner2.trans quiet.owner,rfl,reset2.trans quiet.reset,phase2.trans quiet.phase,idle2.trans quiet.idle,ack2.trans quiet.ack,
    rfl,nmi2.trans quiet.nmi,trap2,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
