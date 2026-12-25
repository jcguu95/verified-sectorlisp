import SlispCompiler.Correctness.FullImageEvCadr3SourceEvents
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Local actual compiler bytes suffice; no original full runtime is assumed. -/
theorem fullCompile_evcadr_site_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (site : SectorLisp.X86.EvCadrSite) (compiled : Full.compile text=.ok image)
    (runtime : RuntimePatchesLoaded image st) (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : st.ip=BitVec.ofNat 16 (SectorLisp.X86.evCadrSiteOffset site)) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.FullCore.execute
      (SectorLisp.X86.evCadrSiteInstruction site) (SectorLisp.X86.evCadrSiteLength site) st) := by
  have window := fullCompile_evcadr_originalWindow compiled runtime
    (offset:=SectorLisp.X86.evCadrSiteOffset site) (length:=SectorLisp.X86.evCadrSiteLength site)
    (by cases site <;> decide) (by cases site <;> decide)
  have consumed := fetch_runtimeOriginalWindow_prefix window cs entry
    (by cases site <;> decide) (by cases site <;> rw [SectorLisp.X86.Binary.size] <;> decide)
  have certificate (suffix : List Nat) : SectorLisp.X86.RuntimeCore.decode
      (((List.range (SectorLisp.X86.evCadrSiteLength site)).map
        (fun i => SectorLisp.X86.binaryByte (SectorLisp.X86.evCadrSiteOffset site+i))) ++ suffix)=
      some (.base (.base (SectorLisp.X86.evCadrSiteInstruction site)),SectorLisp.X86.evCadrSiteLength site) := by
    cases site <;> cases suffix <;> rfl
  have decoded := certificate ((SectorLisp.X86.fetch st).drop (SectorLisp.X86.evCadrSiteLength site))
  rw [←consumed,List.take_append_drop] at decoded
  exact ⟨false,by simp only [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩

/-- The same three-event source witness has three actual CPU/BIOS steps. -/
theorem fullCompile_evcadr3_source_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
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
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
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
  have bios : SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    rw [same];exact SectorLisp.X86.bios_execution_base_steps trace biosWorld
  exact ⟨final,events,run,core,bios,common,finalIP,ax,bound,di,sp,si,memory,words,loaded,resumed⟩

end SlispCompiler.Correctness
