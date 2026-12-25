import SlispCompiler.Correctness.FullImageAssocHead2Events
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_head2_live_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment currentEnvironment binding tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=376)
    (cell : Lisp.fetch semantic.eval.data.heap currentEnvironment=some (binding,tail))
    (word : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr currentEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.assoc2 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=380 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr binding ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let middle := fullImageAssocMovReturned false profiles before
  have middleArch : middle.bus.machine.arch=fullImageAssocMovArch false before.bus.machine.arch :=
    fullImage_assoc_mov_returned_arch false profiles before
  obtain ⟨headRun,headCore,headArch⟩ := fullCompile_assoc_mov_events false profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have middlePre : FullImageCallPre image semantic middle.bus.machine.arch limit reserve localEnvironment := by
    rw [middleArch];exact fullImage_assoc_mov_resources false pre
  have middleIP : middle.bus.machine.arch.ip=378 := by rw [middleArch];change before.bus.machine.arch.ip+2=_;rw [entry];rfl
  have middleQuiet := fullImage_assoc_mov_quiet false profiles before entry quiet
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {middleQuiet with inputs:=rfl}
  obtain ⟨tailRun,tailCore,tailArch⟩ := fullCompile_assoc_mov_events true profiles haltProfile waitProfile compiled middlePre.runtimeWrites middlePre.codeSegment platform middleIP fresh
  let final := fullImageAssocMovReturned true profiles middle
  have finalArch : final.bus.machine.arch=fullImageAssocMovArch true middle.bus.machine.arch :=
    fullImage_assoc_mov_returned_arch true profiles middle
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by rw [finalArch];exact fullImage_assoc_mov_resources true middlePre
  have sourceWord : middle.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr currentEnvironment := by rw [middleArch];exact word
  have fields := fullImage_assoc_mov_cell_words pre.representation.runtime.evaluation cell word pre.bx
  have tailFields := fullImage_assoc_mov_cell_words middlePre.representation.runtime.evaluation cell sourceWord middlePre.bx
  have exactArch : final.bus.machine.arch=SectorLisp.X86.assoc2 before.bus.machine.arch := by
    rw [tailArch,headArch];rfl
  have finalIP : final.bus.machine.arch.ip=380 := by rw [finalArch];change middle.bus.machine.arch.ip+2=_;rw [middleIP];rfl
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr binding := by rw [finalArch,middleArch];exact fields.1
  have si : final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail := by rw [finalArch];exact tailFields.2
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [finalArch,fullImage_assoc_mov_caller_word,middleArch,fullImage_assoc_mov_caller_word]
  have finalQuiet := fullImage_assoc_mov_quiet true profiles middle middleIP fresh
  have ready := middleQuiet.toNativeReady.trans finalQuiet.toNativeReady
  exact ⟨final,_,RunControl.steps_trans (.next headRun (.refl _)) (.next tailRun (.refl _)),
    .succ headCore (.succ tailCore (.zero _)),exactArch,finalIP,di,si,common,words,ready.fresh finalQuiet.queue finalQuiet.cursor⟩

end SlispCompiler.Correctness
