import SlispCompiler.Correctness.FullImageEvconSkipBiosEvents

/- Current heap interfaces for actual Evcon execution. Original proofs and
loader snapshot preserved. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_evcon_skip_live_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment clauses ignored tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=388)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (ignored,tail))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=390 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next tail ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageEvconSkipReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_evcon_skip_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have arch : final.bus.machine.arch=fullImageEvconSkipArch before.bus.machine.arch := fullImage_evcon_skip_returned_arch profiles before
  have cpu := fullCompile_evcon_skip_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail := by
    rw [arch,fullImage_evcon_skip_value,pre.bx,clausesWord]
    simpa [BitVec.add_comm] using fields.2.2
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by
    rw [arch];exact pre.argument_frame rfl rfl rfl rfl rfl rfl rfl pre.environmentWord pre.environmentBound
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by rw [arch];rfl
  have ip : final.bus.machine.arch.ip=390 := by rw [arch];change before.bus.machine.arch.ip+2=390;rw [entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,(show final.bus.machine.prefetch.nextOffset=390 from rfl).trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,
      quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_evcon_skip_noGrant profiles before quiet.unlocked quiet.noGrant,fullImage_evcon_skip_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,core,bios,ip,value,fields.1.2,?_,common,words,resumed⟩
  intro reg notDi;rw [arch]
  simp [fullImageEvconSkipArch,fullImageEvCadrMovArch,fullImageEvCadrMovReg,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notDi]

end SlispCompiler.Correctness
