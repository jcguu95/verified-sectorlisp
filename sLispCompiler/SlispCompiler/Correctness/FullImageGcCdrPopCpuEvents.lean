import SlispCompiler.Correctness.FullImageGcFreshCdrCpuCertificates
import SlispCompiler.Correctness.FullImageFreshPopDiEvents
import SlispCompiler.Correctness.FullImageFreshGcReserveTransport

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual raw315 POP DI derives the saved cdr from SS:SP RAM. Fresh odd
code fetch ends with an empty raw316 queue, ready for the real PUSH AX. -/
theorem fullCompile_gc_cdr_pop_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 315)
    {h : Heap} {mark base nextCell : Nat}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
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
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .di = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧ final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.ip = 316 ∧ final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = 316 ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      (∀ caller : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss caller = SectorLisp.X86.loadWord before.bus.machine.arch .ss caller) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext ∧
      final = fullImageFreshPopDiReturned profiles before := by
  have window := fullCompile_gcCdr_originalWindow compiled runtime
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x5f := by
    rw [fullImageRetCodeAddress,next,cs]
    exact window 0 (by decide)
  have odd : (PrefetchBus.target before.bus.machine).aligned = false := by
    rw [PrefetchBus.target,next,cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]
    decide
  let final := fullImageFreshPopDiReturned profiles before
  have step := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile fresh opcode owner platform coherent
    running noReset previousReset boundary idle noAcknowledge decision noGrant
  have core := fullImage_fresh_pop_di_returned_core profiles before (next.trans entry.symm) opcode
  have cpu := fullImage_native_cpu_step_restrict
    (fullCompile_gc_cdr_pop_cpu compiled runtime cs entry) core
  have queue : final.bus.machine.prefetch.bytes = [] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes = []
    simp [fullImageRetFreshConsumed,odd]
  have cursor : final.bus.machine.prefetch.nextOffset = 316 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset = 316
    simp [fullImageRetFreshConsumed,odd,next]
  have ip : final.bus.machine.arch.ip = 316 := by change before.bus.machine.arch.ip+1 = 316; rw [entry]; rfl
  have finalHeap : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame heap rfl rfl rfl
  refine ⟨final,_,step,cpu,finalHeap,runtime,code,data,rfl,rfl,rfl,rfl,rfl,rfl,ip,queue,cursor,rfl,rfl,
    (fun _ => rfl),owner,rfl,previousReset,boundary,idle,noAcknowledge,rfl,noNmi,noTrap,
    fullImage_fresh_pop_di_returned_noGrant profiles before unlocked noGrant,
    fullImage_fresh_pop_di_returned_decision profiles before noNmi noIntr noTrap,rfl⟩

end SlispCompiler.Correctness
