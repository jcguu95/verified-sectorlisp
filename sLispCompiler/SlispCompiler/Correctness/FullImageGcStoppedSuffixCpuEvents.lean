import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImageXchgFreshEvents
import SlispCompiler.Correctness.FullImageGcReturnMoveEvents
import SlispCompiler.Correctness.FullRuntimeOriginalWindow

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Actual original runtime97/C3 yields XCHG249→RET250. The SAME event/Core
witness transfers the input root DI to AX and returns through the real stack
word, retaining arbitrary staged heap and executable-memory resources. -/
theorem fullCompile_gc_stopped_suffix_cpu_event_execution {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 249) (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = 249) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false)
    {h : Heap} {mark base nextCell : Nat} (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextCell)
    (code : CodeBytesLoaded image before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧ CodeBytesLoaded image final.bus.machine.arch ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di ∧
      final.bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg, reg ≠ .ax → reg ≠ .di → reg ≠ .sp → final.bus.machine.arch.regs reg = before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags = before.bus.machine.arch.flags ∧ final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.world = final.bus.machine.arch.memory ∧ final.inputs = before.inputs ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.prefetch.bytes = [] ∧ final.bus.machine.prefetch.nextOffset = final.bus.machine.arch.ip ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.busOwner = .cpu ∧ final.bus.machine.mode = .running ∧ final.previousReset = false ∧ final.phase = .boundary ∧
      final.bus.cycleActive = false ∧ final.bus.acknowledge = none ∧ final.bus.machine.locked = false ∧ final.bus.machine.pending.nmi = false ∧
      final.bus.machine.arch.flags.trap = false ∧ BusControl.grantDecision final.bus final.inputs.hold = none ∧
      InterruptControl.chooseBoundary final.bus.machine.arch.flags final.bus.machine.pending final.bus.machine.recognition final.inputs.intr = .executeNext := by
  have window := fullCompile_consTail_originalWindow compiled runtime
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x97 := by
    rw [fullImageRetCodeAddress,next,cs]
    exact window 3 (by decide)
  have odd : (PrefetchBus.target before.bus.machine).aligned = false := by
    rw [PrefetchBus.target,next,cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide
  let middle := fullImageXchgFreshReturned profiles before
  let final := fullImageRetFreshReturned profiles middle
  have xchgStep := fullImage_xchg_fresh_event_step profiles haltProfile waitProfile fresh opcode owner platform coherent running
    noReset previousReset boundary idle noAcknowledge decision
  have xchgCore := fullImage_xchg_fresh_returned_core profiles before (next.trans entry.symm) opcode
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x97 := by
    simpa only [fullImageRetCodeAddress,next,entry] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=151::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.core (.xchgReg .ax .di))),1) := by
    rw [fetched];rfl
  have xchgCpu := SectorLisp.X86.ArchitectureCore.base_step_restrict decoded xchgCore
  obtain ⟨ax,di,sp,cx,segments,memory,flags,ip,queue,world,inputs⟩ := fullImage_xchg_fresh_returned_frame profiles before
  change middle.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp at sp
  change middle.bus.machine.arch.segments = before.bus.machine.arch.segments at segments
  change middle.bus.machine.arch.memory = before.bus.machine.arch.memory at memory
  obtain ⟨middleOwner,middleRunning,middleReset,middleBoundary,middleIdle,middleAck,middleUnlocked,middleNmi⟩ := fullImage_xchg_fresh_returned_control profiles before
  have middleQueue : middle.bus.machine.prefetch.bytes = [] := by rw [queue]; simp [fullImageRetFreshConsumed,odd]
  have middleCursor : middle.bus.machine.prefetch.nextOffset = 250 := by rw [queue]; simp [fullImageRetFreshConsumed,odd,next]
  have middleIp : middle.bus.machine.arch.ip = 250 := by rw [ip,entry]; rfl
  have middleOpcode : middle.bus.machine.arch.memory (fullImageRetCodeAddress middle.bus.machine) = 0xc3 := by
    rw [fullImageRetCodeAddress,middleCursor,memory,segments,cs]; exact window 4 (by decide)
  have middleGrant := fullImage_xchg_fresh_returned_noGrant profiles before unlocked noGrant
  have middleDecision := fullImage_xchg_fresh_returned_decision profiles before noNmi noIntr noTrap
  have reset : middle.inputs.reset = false := by rw [inputs]; exact noReset
  have intr : middle.inputs.intr = false := by rw [inputs]; exact noIntr
  have trap : middle.bus.machine.arch.flags.trap = false := by rw [flags]; exact noTrap
  have retStep := fullImage_ret_fresh_event_step profiles haltProfile waitProfile middleQueue middleOpcode (middleOwner.trans owner) platform
    (world.trans memory.symm) middleRunning reset (middleReset.trans previousReset) (middleBoundary.trans boundary)
    (middleIdle.trans idle) (middleAck.trans noAcknowledge) middleDecision middleGrant
  have retCore := fullImageCons_ret_fresh_returned_cpu profiles middle (middleCursor.trans middleIp.symm) middleOpcode
  have finalHeap : SectorLisp.X86.StagedHeap final.bus.machine.arch h mark base nextCell :=
    SectorLisp.X86.stagedHeap_frame heap (congrFun segments .ds) memory cx
  have finalRuntime : RuntimePatchesLoaded image final.bus.machine.arch := by
    intro offset byte selected; change middle.bus.machine.arch.memory _ = byte; rw [memory]; exact runtime offset byte selected
  have finalCode : CodeBytesLoaded image final.bus.machine.arch := by
    intro offset byte selected; change middle.bus.machine.arch.memory _ = byte; rw [memory]; exact code offset byte selected
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro offset byte selected; change middle.bus.machine.arch.memory _ = byte; rw [memory]; exact data offset byte selected
  have finalIp : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    change SectorLisp.X86.loadWord middle.bus.machine.arch .ss (middle.bus.machine.arch.regs .sp) = _
    simp only [SectorLisp.X86.loadWord,segments,memory,sp]
  have finalStack (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset = SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    change SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset = _
    simp only [SectorLisp.X86.loadWord,segments,memory]
  have finalRegisters (reg : Reg) (notAx : reg ≠ .ax) (notDi : reg ≠ .di) (notSp : reg ≠ .sp) :
      final.bus.machine.arch.regs reg = before.bus.machine.arch.regs reg := by
    cases reg <;> first | exact False.elim (notAx rfl) | exact False.elim (notDi rfl) | exact False.elim (notSp rfl) | rfl
  have finalGrant := fullImageRetFreshReturned_noGrant profiles middle middleUnlocked middleGrant
  have finalDecision := fullImageRetFreshReturned_decision profiles middle (middleNmi.trans noNmi) intr trap
  exact ⟨final,_,RunControl.Steps.next xchgStep (RunControl.Steps.next retStep (.refl _)),.succ xchgCpu (.succ retCore (.zero _)),
    finalHeap,finalRuntime,finalCode,finalData,ax,di,congrArg (fun value : Word => value+2) sp,finalRegisters,segments,flags,memory,rfl,inputs,finalIp,rfl,rfl,finalStack,
    middleOwner.trans owner,rfl,middleReset.trans previousReset,middleBoundary.trans boundary,middleIdle.trans idle,middleAck.trans noAcknowledge,
    rfl,middleNmi.trans noNmi,trap,finalGrant,finalDecision⟩

end SlispCompiler.Correctness
