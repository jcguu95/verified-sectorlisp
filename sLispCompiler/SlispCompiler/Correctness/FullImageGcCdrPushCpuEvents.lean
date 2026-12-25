import SlispCompiler.Correctness.FullImageGcFreshCdrCpuCertificates
import SlispCompiler.Correctness.FullImageFreshPushAxEvents
import SlispCompiler.Correctness.FullImageFreshTripleRead
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- PUSH AX316 fetches both actual compiler bytes50/E8. Its stack epochs
save original AX while retaining CALL317's opcode and aligned cursor318. -/
theorem fullCompile_gc_cdr_push_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 316)
    {h : Heap} {mark base nextCell : Nat}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 316)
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
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧
      final.bus.machine.arch.memory = fullImageFreshPushAxWorld before.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.ip = 317 ∧ final.bus.machine.prefetch.bytes = [0xe8] ∧ final.bus.machine.prefetch.nextOffset = 318 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final = fullImageFreshPushAxReturned profiles before := by
  have window := fullCompile_gcCdr_originalWindow compiled runtime
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x50 := by
    rw [fullImageRetCodeAddress,next,cs]
    exact window 1 (by decide)
  have aligned : (PrefetchBus.target before.bus.machine).aligned = true := by
    rw [PrefetchBus.target,next,cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine) = 0xe8 := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,next,cs,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 316+1 =
        SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 317 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    exact window 2 (by decide)
  let final := fullImageFreshPushAxReturned profiles before
  have step := fullImage_fresh_push_ax_event_step profiles haltProfile waitProfile fresh opcode owner platform coherent
    running noReset previousReset boundary idle noAcknowledge decision noGrant
  have core := fullImage_fresh_push_ax_returned_core profiles before (next.trans entry.symm) opcode
  have cpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_cdr_push_cpu compiled runtime cs entry) core
  have queue : final.bus.machine.prefetch.bytes = [0xe8] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes = [0xe8]
    simp [fullImageRetFreshConsumed,aligned,high]
  have cursor : final.bus.machine.prefetch.nextOffset = 318 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset = 318
    simp [fullImageRetFreshConsumed,aligned,next]
  have ip : final.bus.machine.arch.ip = 317 := by change before.bus.machine.arch.ip+1 = 317; rw [entry]; rfl
  have memory : final.bus.machine.arch.memory = (SectorLisp.X86.storeWord before.bus.machine.arch .ss
      (before.bus.machine.arch.regs .sp-2) (before.bus.machine.arch.regs .ax)).memory := rfl
  have finalHeap : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell := by
    apply SectorLisp.X86.stagedHeap_frame (fullImageDataStack_stagedHeap_store heap layout (before.bus.machine.arch.regs .ax)) <;> rfl
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memory]
    exact (runtime.fullImage_stack_store compiled layout.ss layout.upper (value := before.bus.machine.arch.regs .ax)) offset byte member
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memory]
    exact (code.fullImage_stack_store compiled layout.ss layout.upper (value := before.bus.machine.arch.regs .ax)) offset byte member
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte member; rw [memory]
    exact (data.fullImage_stack_store compiled layout floor (value := before.bus.machine.arch.regs .ax)) offset byte member
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp) = before.bus.machine.arch.regs .ax := by
    change SectorLisp.X86.read16 (fullImageFreshPushAxWorld before.bus.machine.arch) (fullImageFreshPushAxAddress before.bus.machine.arch) = _
    rw [fullImageFreshPushAxWorld,SectorLisp.X86.write16_at]
  exact ⟨final,_,step,cpu,finalHeap,finalRuntime,finalCode,finalData,rfl,rfl,rfl,rfl,rfl,rfl,saved,ip,queue,cursor,rfl,rfl,
    owner,rfl,previousReset,boundary,idle,noAcknowledge,rfl,noNmi,noTrap,
    fullImage_fresh_push_ax_returned_noGrant profiles before unlocked noGrant,
    fullImage_fresh_push_ax_returned_decision profiles before noNmi noIntr noTrap,rfl⟩

end SlispCompiler.Correctness
