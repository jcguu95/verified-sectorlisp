import SlispCompiler.Correctness.FullImagePairlisEnvXchgContinuation
import SlispCompiler.Correctness.FullImageXchgFreshEvents
import SlispCompiler.Correctness.FullImagePairlisConsPrepResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImagePairlisConsPrep2Returned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImagePairlisEnvXchgReturned profiles (fullImageXchgFreshReturned profiles before)

/-- Actual358 XCHG AX/DI retains raw35992, then queued XCHG AX/DX
leaves a fresh360 CALL entry. DX temporarily holds represented q; original
DX/environment moves to AX and the fresh binding moves to DI. -/
theorem fullCompile_pairlis_cons_prep2_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment q : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=358) (argument : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr q)
    (qBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next q)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events
        (.ordinary (fullImagePairlisConsPrep2Returned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch limit reserve q ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.ip=360 ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .di=before.bus.machine.arch.regs .ax ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .dx=SectorLisp.X86.encodePtr q ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisConsPrep2Returned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisConsPrep2Returned profiles before) := by
  have window := fullCompile_pairlis_originalWindow compiled pre.runtimeWrites (offset := 358) (length := 2) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x97 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 358=151 by rfl] using window 0 (by decide)
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x92 := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 358+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 359 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide]
    simpa [show SectorLisp.X86.binaryByte 359=146 by rfl] using window 1 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by rw [PrefetchBus.target,quiet.cursor,entry,fixed];decide
  let middle := fullImageXchgFreshReturned profiles before
  let final := fullImagePairlisConsPrep2Returned profiles before
  have run1 := fullImage_xchg_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core1 : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch middle.bus.machine.arch :=
    fullCompile_pairlis_site_core .binding false compiled pre.runtimeWrites pre.codeSegment entry
  have queue1 : middle.bus.machine.prefetch.bytes=[0x92] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_
    simp only [fullImageRetFreshConsumed,aligned,↓reduceIte,high]
  have cursor1 : middle.bus.machine.prefetch.nextOffset=360 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=360
    rw [quiet.cursor,entry,aligned];rfl
  have entry1 : middle.bus.machine.arch.ip=359 := by change before.bus.machine.arch.ip+1=359;rw [entry];rfl
  have grant1 := fullImage_xchg_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant
  have decision1 := fullImage_xchg_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have run2 := fullImagePairlis_env_xchg_event_step (before := middle) profiles haltProfile waitProfile queue1 platform rfl rfl
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decision1
  have core2 : SectorLisp.X86.ArchitectureCore.Step middle.bus.machine.arch final.bus.machine.arch :=
    fullCompile_pairlis_env_xchg_returned_core profiles middle compiled pre.runtimeWrites pre.codeSegment entry1
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve q :=
    pre.argument_frame rfl rfl rfl rfl rfl rfl rfl argument qBound
  have ip : final.bus.machine.arch.ip=360 := by change before.bus.machine.arch.ip+1+1=360;rw [entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := rfl,inputs := rfl,queue := rfl,cursor := cursor1.trans ip.symm,owner := quiet.owner,running := rfl,
    noReset := quiet.noReset,previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,
    acknowledge := quiet.acknowledge,unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_pairlis_env_xchg_queued_returned_noGrant profiles middle rfl grant1,
    decision := fullImage_pairlis_env_xchg_queued_returned_decision profiles middle quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,RunControl.Steps.next run1 (.next run2 (.refl _)),.succ core1 (.succ core2 (.zero _)),common,ip,rfl,rfl,argument,rfl,rfl,rfl,fun _ => rfl,resumed⟩

end SlispCompiler.Correctness
