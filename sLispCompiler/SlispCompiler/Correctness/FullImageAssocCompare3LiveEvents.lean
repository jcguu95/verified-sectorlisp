import SlispCompiler.Correctness.FullImageAssocCompare3Events
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageAssocHead2LiveEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_compare3_live_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment key currentEnvironment binding tail other value : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=376)
    (environmentCell : Lisp.fetch semantic.eval.data.heap currentEnvironment=some (binding,tail))
    (bindingCell : Lisp.fetch semantic.eval.data.heap binding=some (other,value))
    (keyBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next key)
    (keyWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key)
    (environmentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr currentEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.assoc3 before.bus.machine.arch ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr key ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr tail ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr binding+2 ∧
      (final.bus.machine.arch.flags.zero=true ↔ key=other) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x75 381 382 := by
  obtain ⟨middle,headEvents,headRun,headCore,headArch,headIP,headDI,headSI,common,words,headQuiet⟩ :=
    fullCompile_assoc_head2_live_events profiles haltProfile waitProfile compiled pre  entry environmentCell environmentWord platform quiet
  have fresh : FullImageGcRecursiveEventQuiet middle middle := {headQuiet with inputs:=rfl}
  obtain ⟨tailRun,tailCore,tailArch⟩ := fullCompile_assoc_scas_events profiles haltProfile waitProfile compiled common.runtimeWrites common.codeSegment headIP platform fresh
  let final := fullImageAssocScasReturned profiles middle
  have arch : final.bus.machine.arch=SectorLisp.X86.assoc3 before.bus.machine.arch := by rw [tailArch,headArch];rfl
  have es : before.bus.machine.arch.segments .es=before.bus.machine.arch.segments .ds := by rw [pre.extraSegment,pre.dataSegment]
  obtain ⟨ax,si,di,zf⟩ := SectorLisp.X86.assoc_compare_binding pre.representation.runtime.evaluation.heap
    environmentCell bindingCell keyBound keyWord environmentWord pre.bx es pre.direction
  have finalCommon : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by
    rw [fullImage_assoc_scas_returned_arch];exact fullImage_assoc_scas_resources common
  have finalWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [fullImage_assoc_scas_returned_arch,fullImage_assoc_scas_caller_word];exact words offset
  have finalQuiet := fullCompile_assoc_scas_quiet profiles compiled common.runtimeWrites common.codeSegment headIP fresh
  have ready := headQuiet.toNativeReady.trans finalQuiet.toNativeReady
  exact ⟨final,_,RunControl.steps_trans headRun (.next tailRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans headCore (.succ tailCore (.zero _)),arch,
    by rw [arch];exact ax,by rw [arch];exact si,by rw [arch];exact di,by rw [arch];exact zf,
    finalCommon,finalWords,ready.queued finalQuiet.queue finalQuiet.cursor finalQuiet.entry⟩

end SlispCompiler.Correctness
