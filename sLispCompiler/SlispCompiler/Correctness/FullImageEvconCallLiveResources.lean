import SlispCompiler.Correctness.FullImageStackBoundaryLive
import SlispCompiler.Correctness.FullImageEvconCallResources

/- Actual predicate CALL ingress with current heap and live resources.
Original proofs and loader snapshot preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_call_live_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) (entry : before.bus.machine.arch.ip=394)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageEvconCallReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconCallReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageEvconCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
      (FullImageStackBoundary before.bus.machine.arch → FullImageStackBoundary (fullImageEvconCallReturned profiles before).bus.machine.arch) ∧
      (fullImageEvconCallReturned profiles before).bus.machine.arch.ip=409 ∧
      SectorLisp.X86.loadWord (fullImageEvconCallReturned profiles before).bus.machine.arch .ss
        ((fullImageEvconCallReturned profiles before).bus.machine.arch.regs .sp)=397 ∧
      FullImageGcRecursiveEventQuiet before (fullImageEvconCallReturned profiles before) := by
  have run := fullCompile_evcon_call_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment
    quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_evcon_call_returned_core profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have common : FullImageCallPre image semantic (fullImageEvconCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment :=
    fullImage_evcon_call_common compiled pre covered
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨ds,ss,by rw [offset];omega,by rw [offset];have := pre.room.upper;omega⟩
  obtain ⟨ip,cursor,returnWord⟩ := fullImage_evcon_call_returned_entry profiles before entry
  have resumed : FullImageGcRecursiveEventQuiet before (fullImageEvconCallReturned profiles before) := {
    world := rfl,inputs := rfl,queue := rfl,cursor := cursor.trans ip.symm,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImageEvconCallReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImageEvconCallReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  have boundaryFrame : FullImageStackBoundary before.bus.machine.arch → FullImageStackBoundary (fullImageEvconCallReturned profiles before).bus.machine.arch := by
    intro boundary
    exact boundary.evcon_call compiled pre (by omega)
  exact ⟨_,run,core,common,boundaryFrame,ip,returnWord,resumed⟩

end SlispCompiler.Correctness
