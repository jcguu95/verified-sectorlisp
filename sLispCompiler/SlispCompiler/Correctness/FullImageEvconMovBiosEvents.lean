import SlispCompiler.Correctness.FullImageEvconMovQueue

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_evcon_mov_si (st : ArchitecturalState) :
    (fullImageEvconMovArch st).regs .si=SectorLisp.X86.loadWord st .ds (st.regs .di) := by
  simp [fullImageEvconMovArch,fullImageEvconMovValue,fullImageEvconMovAddress,fullImageEvconMovEA,
    ExecutionData.advance,ControlFlow.nextIP,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
    SectorLisp.X86.loadWord,operandAddress,effectiveOffset,EA16.defaultSegment]

/-- Actual source clauses determine SI at the queued MOV391 successor.
All saved stack words survive and the actual RAM decoder supplies BIOS CPU. -/
theorem fullCompile_evcon_mov_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment clauses clause rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x8b 391 392) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next clause ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0xad 393 394 := by
  let final := fullImageEvconMovReturned profiles before
  have arch : final.bus.machine.arch=fullImageEvconMovArch before.bus.machine.arch := fullImage_evcon_mov_returned_arch profiles before
  obtain ⟨run,core⟩ := fullCompile_evcon_mov_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  have cpu := fullCompile_evcon_mov_cpu compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di)=SectorLisp.X86.encodePtr clause := by
    rw [clausesWord];exact fields.2.1
  have result : final.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause := by rw [arch,fullImage_evcon_mov_si];exact value
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by rw [arch];exact fullImage_evcon_mov_resources pre
  have loaded : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact data
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_evcon_mov_caller_word _ _
  have finalQuiet := fullCompile_evcon_mov_quiet profiles compiled pre.runtimeWrites pre.codeSegment quiet
  refine ⟨final,_,run,core,bios,result,fields.1.1,?_,common,loaded,words,finalQuiet⟩
  intro reg distinct
  rw [arch]
  simp [fullImageEvconMovArch,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,distinct]

end SlispCompiler.Correctness
