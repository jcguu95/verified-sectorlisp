import SlispCompiler.Correctness.FullImagePairlisSecondConsCallEvents
import SlispCompiler.Correctness.FullImagePairlisFirstConsCallResources
import SlispCompiler.Correctness.FullImageConsReadResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Both near CALL displacements have the same actual two-byte stack store
and non-IP frame. Keep the second call's true target/return proof separate. -/
theorem fullImage_pairlis_second_cons_call_common {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : SectorLisp.X86.State} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) :
    FullImageCallPre image semantic (fullImagePairlisSecondConsCallArch st) limit childReserve localEnvironment := by
  have first := fullImage_pairlis_first_cons_call_resources compiled pre covered
  have memory : (fullImagePairlisSecondConsCallArch st).memory=(fullImagePairlisFirstConsCallArch st).memory := rfl
  have segments : (fullImagePairlisSecondConsCallArch st).segments=(fullImagePairlisFirstConsCallArch st).segments := by funext segment;cases segment <;> rfl
  have regs : (fullImagePairlisSecondConsCallArch st).regs=(fullImagePairlisFirstConsCallArch st).regs := by funext register;cases register <;> rfl
  have direction : (fullImagePairlisSecondConsCallArch st).flags.direction=(fullImagePairlisFirstConsCallArch st).flags.direction := rfl
  exact first.readonly_control memory segments regs direction

/-- Higher caller words are identical for the two displacement encodings. -/
theorem fullImage_pairlis_second_cons_call_caller_word {st : SectorLisp.X86.State}
    (ss : st.segments .ss=0x7c0) (lower : 2≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    {offset : Word} (above : (st.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
    SectorLisp.X86.loadWord (fullImagePairlisSecondConsCallArch st) .ss offset=SectorLisp.X86.loadWord st .ss offset := by
  have memory : (fullImagePairlisSecondConsCallArch st).memory=(fullImagePairlisFirstConsCallArch st).memory := rfl
  have segment : (fullImagePairlisSecondConsCallArch st).segments .ss=(fullImagePairlisFirstConsCallArch st).segments .ss := rfl
  unfold SectorLisp.X86.loadWord
  rw [memory,segment]
  exact fullImage_pairlis_first_cons_call_caller_word (st := st) ss lower upper above bounded

/-- The actual360 fresh CALL constructs true363 and240, preserving complete
source/common/data views under the real two-byte reserve charge. -/
theorem fullCompile_pairlis_second_cons_call_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) (entry : before.bus.machine.arch.ip=360)
    (data : DataBytesLoaded image before.bus.machine.arch) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImagePairlisSecondConsCallReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch ∧
      (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.ip=240 ∧
      SectorLisp.X86.loadWord (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch .ss
        ((fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.regs .sp)=363 ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisSecondConsCallReturned profiles before) := by
  have run := fullCompile_pairlis_second_cons_call_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment
    quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_pairlis_second_cons_call_returned_core profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have common : FullImageCallPre image semantic (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment :=
    fullImage_pairlis_second_cons_call_common compiled pre covered
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨ds,ss,by rw [offset];omega,by rw [offset];have := pre.room.upper;omega⟩
  obtain ⟨runtime,native,lastData⟩ := fullCompile_pairlis_second_cons_call_returned_byte_views profiles before compiled pre.runtimeWrites pre.nativeCode data layout (by rw [offset];omega)
  obtain ⟨ip,cursor,returnWord⟩ := fullImage_pairlis_second_cons_call_returned_entry profiles before entry
  have resumed : FullImageGcRecursiveEventQuiet before (fullImagePairlisSecondConsCallReturned profiles before) := {
    world := rfl,inputs := rfl,queue := rfl,cursor := cursor.trans ip.symm,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImagePairlisSecondConsCallReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImagePairlisSecondConsCallReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,lastData,ip,returnWord,resumed⟩

end SlispCompiler.Correctness
