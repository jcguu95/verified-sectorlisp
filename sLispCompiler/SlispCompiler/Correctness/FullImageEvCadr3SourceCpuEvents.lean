import SlispCompiler.Correctness.FullImageEvCadr3SourceBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- The same three-event source witness has three actual CPU/BIOS steps. -/
theorem fullCompile_evcadr3_source_cpu_events
    (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    {limit reserve : Nat} {localEnvironment saved ignored bodyTail body rest : Ptr}
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=404) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (savedWord : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr saved)
    (tailCell : AssemblyLisp.fetch semantic.eval saved=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (data : DataBytesLoaded image before.bus.machine.arch) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=409 ∧ final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr body ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next body ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr bodyTail ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImagePairlisQueuedQuiet before final 0xe9 409 410 := by
  obtain ⟨final,events,run,core,same,common,ax,bound,di,sp,si,memory,words,loaded,resumed⟩ :=
    fullCompile_evcadr3_source_events profiles haltProfile waitProfile compiled pre entry upper savedWord tailCell bodyCell data platform quiet
  let st := before.bus.machine.arch
  have firstIP : (SectorLisp.X86.evCadr1 st).ip=405 := by change st.ip+1=405;rw [entry];rfl
  have secondIP : (SectorLisp.X86.evCadr2 st).ip=407 := by change st.ip+1+2=407;rw [entry];rfl
  have finalIP : final.bus.machine.arch.ip=409 := by rw [same];change st.ip+1+2+2=409;rw [entry];rfl
  have first := fullCompile_evcadr_site_cpu .restore compiled pre.runtimeWrites pre.codeSegment entry
  have second := fullCompile_evcadr_site_cpu .tail compiled (st:=SectorLisp.X86.evCadr1 st) pre.runtimeWrites pre.codeSegment firstIP
  have third := fullCompile_evcadr_site_cpu .body compiled (st:=SectorLisp.X86.evCadr2 st) pre.runtimeWrites pre.codeSegment secondIP
  have trace : SectorLisp.X86.RuntimeCore.Steps 3 st (SectorLisp.X86.evCadr3 st) := .succ first (.succ second (.succ third (.zero _)))
  have bios : SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch := by
    rw [same];exact trace
  exact ⟨final,events,run,core,bios,common,finalIP,ax,bound,di,sp,si,memory,words,loaded,resumed⟩

end SlispCompiler.Correctness
