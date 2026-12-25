import SlispCompiler.Correctness.FullImageEvCadrRestoreEvents
import SlispCompiler.Correctness.FullImageEvCadrMovEvents
import SlispCompiler.Correctness.FullImagePairlisConsPrepResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_evcadr_mov_common {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (body : Bool) (profiles : ExecutionData.Profiles)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment) :
    FullImageCallPre image semantic (fullImageEvCadrMovReturned body profiles before).bus.machine.arch limit reserve localEnvironment := by
  rw [fullImage_evcadr_mov_returned_arch]
  cases body <;> exact pre.argument_frame rfl rfl rfl rfl rfl rfl rfl pre.environmentWord pre.environmentBound

/-- Actual404/405/407 derive the source body from the real saved SS:SP word.
The same three-event witness retains patched409E9 for native Eval. -/
theorem fullCompile_evcadr3_source_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment saved ignored bodyTail body rest : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=404) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (savedWord : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr saved)
    (tailCell : AssemblyLisp.fetch semantic.eval saved=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (data : DataBytesLoaded image before.bus.machine.arch)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.evCadr3 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImagePairlisQueuedQuiet before final 0xe9 409 410 := by
  obtain ⟨popEvent,popRun,popCore,popCommon,popDi,popSp,popAx,popSi,popWords,popQuiet⟩ :=
    fullCompile_evcadr_restore_events profiles haltProfile waitProfile compiled pre entry upper platform quiet
  let popped := fullImageFreshPopDiReturned profiles before
  obtain ⟨tailRun,tailCore,tailArch⟩ := fullCompile_evcadr_mov_events (before := popped) false profiles haltProfile waitProfile
    compiled popCommon.runtimeWrites popCommon.codeSegment platform {popQuiet with inputs := rfl}
  let tailed := fullImageEvCadrMovReturned false profiles popped
  have tailCommon := fullImage_evcadr_mov_common false profiles popCommon
  have tailQuiet := fullImage_evcadr_mov_quiet false profiles popped {popQuiet with inputs := rfl}
  obtain ⟨bodyRun,bodyCore,bodyArch⟩ := fullCompile_evcadr_mov_events (before := tailed) true profiles haltProfile waitProfile
    compiled tailCommon.runtimeWrites tailCommon.codeSegment platform {tailQuiet with inputs := rfl}
  let final := fullImageEvCadrMovReturned true profiles tailed
  have finalCommon := fullImage_evcadr_mov_common true profiles tailCommon
  have finalQuiet := fullImage_evcadr_mov_quiet true profiles tailed {tailQuiet with inputs := rfl}
  have popArch : popped.bus.machine.arch=SectorLisp.X86.evCadr1 before.bus.machine.arch := rfl
  have same : final.bus.machine.arch=SectorLisp.X86.evCadr3 before.bus.machine.arch := by
    rw [bodyArch,tailArch,popArch];rfl
  have tailWords := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation tailCell
  have bodyWords := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation bodyCell
  have readTail : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .bx+
      SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp))=SectorLisp.X86.encodePtr bodyTail := by
    rw [pre.bx,savedWord,BitVec.add_comm];exact tailWords.2.2
  have readBody : SectorLisp.X86.loadWord before.bus.machine.arch .ds (SectorLisp.X86.loadWord before.bus.machine.arch .ds
      (before.bus.machine.arch.regs .bx+SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)))=SectorLisp.X86.encodePtr body := by
    rw [readTail];exact bodyWords.2.1
  have result := SectorLisp.X86.evcadr_result before.bus.machine.arch
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [same];exact result.2.2.2.2.2.2.2.2.1
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [same];exact result.2.2.2.2.2.2.2.2.2.1
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  exact ⟨final,_,.next popRun (.next tailRun (.next bodyRun (.refl _))),.succ popCore (.succ tailCore (.succ bodyCore (.zero _))),
    same,finalCommon,by rw [same];exact result.2.1.trans readBody,bodyWords.1.1,by rw [same];exact result.1.trans readTail,
    by rw [same];exact result.2.2.1,by rw [same];exact result.2.2.2.2.1,memory,words,loaded,
    {finalQuiet with inputs := finalQuiet.inputs.trans (tailQuiet.inputs.trans popQuiet.inputs)}⟩

end SlispCompiler.Correctness
