import SlispCompiler.Correctness.FullImageEvlisHeadCallEvents
import SlispCompiler.Correctness.FullImagePairlisFirstConsCallResources
import SlispCompiler.Correctness.FullImageConsReadResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Both near CALL displacements have the same actual two-byte stack store
and non-IP frame. Keep Evlis's true target/return proof separate. -/
theorem fullImage_evlis_head_call_common {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {st : SectorLisp.X86.State} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) :
    FullImageCallPre image semantic (fullImageEvlisHeadCallArch st) limit childReserve localEnvironment := by
  have first := fullImage_pairlis_first_cons_call_resources compiled pre covered
  have memory : (fullImageEvlisHeadCallArch st).memory=(fullImagePairlisFirstConsCallArch st).memory := rfl
  have segments : (fullImageEvlisHeadCallArch st).segments=(fullImagePairlisFirstConsCallArch st).segments := by funext segment;cases segment <;> rfl
  have regs : (fullImageEvlisHeadCallArch st).regs=(fullImagePairlisFirstConsCallArch st).regs := by funext register;cases register <;> rfl
  have direction : (fullImageEvlisHeadCallArch st).flags.direction=(fullImagePairlisFirstConsCallArch st).flags.direction := rfl
  exact first.readonly_control memory segments regs direction

/-- Higher caller words are identical for the two displacement encodings. -/
theorem fullImage_evlis_head_call_caller_word {st : SectorLisp.X86.State}
    (ss : st.segments .ss=0x7c0) (lower : 2≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768)
    {offset : Word} (above : (st.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
    SectorLisp.X86.loadWord (fullImageEvlisHeadCallArch st) .ss offset=SectorLisp.X86.loadWord st .ss offset := by
  have memory : (fullImageEvlisHeadCallArch st).memory=(fullImagePairlisFirstConsCallArch st).memory := rfl
  have segment : (fullImageEvlisHeadCallArch st).segments .ss=(fullImagePairlisFirstConsCallArch st).segments .ss := rfl
  unfold SectorLisp.X86.loadWord
  rw [memory,segment]
  exact fullImage_pairlis_first_cons_call_caller_word (st := st) ss lower upper above bounded

/-- The actual231 queued CALL constructs true234 and409, preserving complete
source/common/data views under the real two-byte reserve charge. -/
theorem fullCompile_evlis_head_call_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (covered : 2+childReserve≤reserve) (entry : before.bus.machine.arch.ip=231)
    (data : DataBytesLoaded image before.bus.machine.arch) (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xe8 231 232) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageEvlisHeadCallReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch ∧
      (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.ip=409 ∧
      SectorLisp.X86.loadWord (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch .ss
        ((fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.regs .sp)=234 ∧
      FullImageGcRecursiveEventQuiet before (fullImageEvlisHeadCallReturned profiles before) := by
  have run := fullCompile_evlis_head_call_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment
    quiet.queue quiet.cursor quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
    quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullCompile_evlis_head_call_returned_core profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have common : FullImageCallPre image semantic (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch limit childReserve localEnvironment :=
    fullImage_evlis_head_call_common compiled pre covered
  have ds : before.bus.machine.arch.segments .ds=0x7c0 := pre.representation.runtime.evaluation.heap.ds
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨ds,ss,by rw [offset];omega,by rw [offset];have := pre.room.upper;omega⟩
  obtain ⟨runtime,native,lastData⟩ := fullCompile_evlis_head_call_returned_byte_views profiles before compiled pre.runtimeWrites pre.nativeCode data layout (by rw [offset];omega)
  obtain ⟨ip,cursor,returnWord⟩ := fullImage_evlis_head_call_returned_entry profiles before entry
  have resumed : FullImageGcRecursiveEventQuiet before (fullImageEvlisHeadCallReturned profiles before) := {
    world := rfl,inputs := rfl,queue := rfl,cursor := cursor.trans ip.symm,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImageEvlisHeadCallReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImageEvlisHeadCallReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,lastData,ip,returnWord,resumed⟩

end SlispCompiler.Correctness
