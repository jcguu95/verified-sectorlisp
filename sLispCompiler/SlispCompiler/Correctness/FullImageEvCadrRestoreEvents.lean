import SlispCompiler.Correctness.FullImageEvCadrCode
import SlispCompiler.Correctness.FullImagePairlisRestoreEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual404 reads the saved caller word and retains the real4058B opcode. -/
theorem fullCompile_evcadr_restore_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=404) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageFreshPopDiReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageFreshPopDiReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImageFreshPopDiReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before (fullImageFreshPopDiReturned profiles before) 0x8b 405 406 := by
  have window := fullCompile_evcadr_originalWindow compiled pre.runtimeWrites (offset := 404) (length := 2) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5f := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 404=95 by rfl] using window 0 (by decide)
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0x8b := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 404+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 405 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide]
    simpa [show SectorLisp.X86.binaryByte 405=139 by rfl] using window 1 (by decide)
  let final := fullImageFreshPopDiReturned profiles before
  have run := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_fresh_pop_di_returned_core profiles before quiet.cursor opcode
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := fullImage_pairlis_pop_resources pre upper
  have queue : final.bus.machine.prefetch.bytes=[0x8b] := by change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_;simp [fullImageRetFreshConsumed,aligned,high]
  have cursor : final.bus.machine.prefetch.nextOffset=406 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=406
    rw [quiet.cursor,entry,aligned];rfl
  have ip : final.bus.machine.arch.ip=405 := by change before.bus.machine.arch.ip+1=405;rw [entry];rfl
  have resumed : FullImagePairlisQueuedQuiet before final 0x8b 405 406 := {
    world := rfl,inputs := rfl,queue := queue,cursor := cursor,entry := ip,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_fresh_pop_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_fresh_pop_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,rfl,rfl,rfl,rfl,fun _ => rfl,resumed⟩

end SlispCompiler.Correctness
