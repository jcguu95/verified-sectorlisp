import SlispCompiler.Correctness.FullImageEvCadr3SourceCpuEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImageEvalPatchEvents
import SlispCompiler.Correctness.FullImageConsPatchResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual EvCadr reads followed by the retained409E9 patch construct native
label4 with the source body and real remaining return word. -/
theorem fullCompile_evcadr4_native_cpu_events {text : String} {image : Image}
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
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧ SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,firstEvents,firstRun,firstCore,firstCpu,firstCommon,firstIp,firstAx,bodyBound,firstDi,firstSp,firstSi,firstMemory,firstWords,firstData,firstQuiet⟩ :=
    fullCompile_evcadr3_source_cpu_events profiles haltProfile waitProfile compiled pre entry upper savedWord tailCell bodyCell data platform quiet
  obtain ⟨final,patchEvent,patchRun,patchCore,patchIp,patchQueue,patchCursor,frame⟩ :=
    fullCompile_eval_patch_event_execution (before := middle) profiles haltProfile waitProfile compiled firstCommon.runtimeWrites firstCommon.codeSegment
      (fullCompile_label4 compiled) firstQuiet.entry firstQuiet.queue firstQuiet.cursor firstQuiet.owner platform firstQuiet.world firstQuiet.running
      firstQuiet.noReset firstQuiet.previousReset firstQuiet.boundary firstQuiet.idle firstQuiet.acknowledge firstQuiet.decision firstQuiet.unlocked
      firstQuiet.noGrant firstQuiet.noNmi firstQuiet.noIntr firstQuiet.noTrap
  have reference := fullImageCons_selectedPatch_cpu
    (offset := 409) (length := 6) (label := 4)
    (fullCompile_runtimeBuiltShape compiled) (fullCompile_loaderCertificate compiled).runtimeUnique
    firstCommon.runtimeWrites firstCommon.codeSegment firstIp (fullCompile_label4 compiled)
    (by decide) (by decide) (by intro runtime index built bound;exact buildRuntime_evalPatch_getElem? (fullCompile_label4 compiled) built (by omega))
  have patchCpu := fullImage_native_cpu_step_restrict reference patchCore
  have common := firstCommon.native_jump_frame frame
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := (congrFun frame.regs .sp).trans firstSp
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (frame.stackWord offset).trans (firstWords offset)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [frame.memory];exact firstData i byte member
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := frame.world.trans frame.memory.symm,inputs := frame.inputs.trans firstQuiet.inputs,queue := patchQueue,cursor := patchCursor,
    owner := frame.owner.trans firstQuiet.owner,running := frame.running,
    noReset := by rw [frame.inputs];exact firstQuiet.noReset,previousReset := frame.reset.trans firstQuiet.previousReset,
    boundary := frame.phase.trans firstQuiet.boundary,idle := frame.idle.trans firstQuiet.idle,acknowledge := frame.ack.trans firstQuiet.acknowledge,
    unlocked := frame.unlocked,noNmi := frame.nmi.trans firstQuiet.noNmi,noIntr := by rw [frame.inputs];exact firstQuiet.noIntr,
    noTrap := (congrArg SectorLisp.X86.Flags.trap frame.flags).trans firstQuiet.noTrap,noGrant := frame.grant,decision := frame.decision }
  exact ⟨final,_,RunControl.steps_trans firstRun (.next patchRun (.refl _)),fullImageConsCpu_steps_trans firstCpu (.succ patchCpu (.zero _)),
    common,patchIp,(congrFun frame.regs .ax).trans firstAx,bodyBound,(congrFun frame.regs .di).trans firstDi,stack,
    (congrFun frame.regs .si).trans firstSi,frame.memory.trans firstMemory,by rw [stack];exact words _,words,loaded,resumed⟩

end SlispCompiler.Correctness
