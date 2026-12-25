import SlispCompiler.Correctness.FullImageEvconSelectedBodyBiosEvents
import SlispCompiler.Correctness.FullImageEvalPatchQueuedBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The compiler's retained 409E9 follows the four actual selected-body
instructions to native Eval, preserving source body and true caller words. -/
theorem fullCompile_evcon_selected_native_body_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest ignored bodyTail body bodyRest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=402)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (tailCell : AssemblyLisp.fetch semantic.eval clause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,bodyRest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 5 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨selected,firstEvents,firstRun,firstCore,firstBios,firstIP,firstAX,bodyBound,firstDI,firstSP,firstSI,firstCommon,firstData,firstWords,firstQuiet⟩ :=
    fullCompile_evcon_selected_body_bios_events biosWorld profiles haltProfile waitProfile compiled pre data entry covered dataLower
      clausesCell tailCell bodyCell clausesWord platform quiet
  have ready : FullImagePairlisQueuedQuiet selected selected 0xe9 409 410 := {firstQuiet with inputs:=rfl}
  obtain ⟨final,patchEvents,patchRun,patchCore,patchBios,arch,common,loaded,words,resumed⟩ :=
    fullCompile_eval_patch_queued_bios_events biosWorld profiles haltProfile waitProfile compiled firstCommon firstData firstIP platform ready
  have appended := SectorLisp.X86.bios_execution_append firstBios patchBios
  have bios : SectorLisp.X86.BiosExecution 5 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using appended
  refine ⟨final,_,RunControl.steps_trans firstRun patchRun,fullImageGcArchitectureCore_steps_trans firstCore patchCore,
    bios,?_,?_,bodyBound,?_,?_,?_,common,loaded,
    fun offset above bounded => (words offset).trans (firstWords offset above bounded),
    {resumed with inputs:=resumed.inputs.trans firstQuiet.inputs}⟩
  · rw [arch];rfl
  · rw [arch];exact firstAX
  · rw [arch];exact firstDI
  · rw [arch];exact firstSP
  · rw [arch];exact firstSI

end SlispCompiler.Correctness
