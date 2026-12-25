import SlispCompiler.Correctness.FullImagePutCharDispatchBiosEvents
import SlispCompiler.Correctness.FullImagePutCharExchangeBiosEvents
import SlispCompiler.Correctness.FullImageRuntimeRetLiveExecution
import SectorLisp.X86.PutCharReturn

/- Actual non-CR CMP153/JE155/XCHG157/RET158 with the exact changing DX role.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_put_char_return_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=153)
    (notCr : SectorLisp.X86.readByteReg before.bus.machine.arch .al≠BitVec.ofNat 8 13)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.putCharReturn before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr localEnvironment ∧
      final.bus.machine.arch.regs .dx=before.bus.machine.arch.regs .ax ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧ final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨dispatched,events1,run1,cpu1,core1,bios1,arch1,ip1,regs1,memory1,segments1,direction1,common1,data1,words1,ready1,queue1,cursor1⟩ :=
    fullCompile_put_char_dispatch_bios_events world profiles haltProfile waitProfile compiled pre data entry notCr platform quiet
  obtain ⟨exchanged,event2,run2,cpu2,core2,bios2,arch2,ip2,ax2,dx2,regs2,memory2,segments2,flags2,common2,data2,words2,quiet2⟩ :=
    fullCompile_put_char_exchange_bios_events world profiles haltProfile waitProfile compiled common1 data1 ip1 queue1 cursor1 platform {ready1 with inputs:=rfl}
  have sp2 : exchanged.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    (regs2 .sp (by decide) (by decide)).trans (congrFun regs1 .sp)
  have upper2 : (exchanged.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp2];exact upper
  have window := fullCompile_print_body_originalWindow (offset:=158) (length:=1) compiled pre.runtimeWrites (Or.inl ⟨by decide,by decide⟩)
  have opcode : exchanged.bus.machine.arch.memory (SectorLisp.X86.physical (exchanged.bus.machine.arch.segments .cs) exchanged.bus.machine.arch.ip)=0xc3 := by
    rw [memory2,memory1,segments2,segments1,pre.codeSegment,ip2];exact window 0 (by decide)
  obtain ⟨final,event3,run3,core3,cpu3,bios3,arch3,returned3,sp3,regs3,common3,words3,quiet3⟩ :=
    fullImage_runtime_ret_live_execution world false profiles haltProfile waitProfile common2 opcode quiet2.queue
      (by change exchanged.bus.machine.prefetch.nextOffset=exchanged.bus.machine.arch.ip+0
          have zero : exchanged.bus.machine.arch.ip+0=exchanged.bus.machine.arch.ip := BitVec.add_zero _
          exact quiet2.cursor.trans zero.symm) upper2 platform {quiet2.toNativeReady with inputs:=rfl}
  have canonical : final.bus.machine.arch=SectorLisp.X86.putCharReturn before.bus.machine.arch := by rw [arch3,arch2,arch1];rfl
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch3];exact memory2.trans memory1
  have segments : final.bus.machine.arch.segments=before.bus.machine.arch.segments := by rw [arch3];exact segments2.trans segments1
  have restored : FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) :=
    common2.return_control_restore (by rw [arch3];rfl) (by rw [arch3];rfl) (by rw [arch3];rfl) upper2 (by rw [arch3];rfl)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans cpu1 (.succ cpu2 (.succ cpu3 (.zero _)))
  refine ⟨final,_,RunControl.steps_trans run1 (.next run2 (.next run3 (.refl _))),cpu,
    fullImageGcArchitectureCore_steps_trans core1 (.succ core2 (.succ core3 (.zero _))),SectorLisp.X86.bios_execution_base_steps cpu world,
    canonical,?_,?_,?_,?_,?_,memory,segments,restored,loaded,fun offset => (words3 offset).trans ((words2 offset).trans (words1 offset)),
    {quiet3 with inputs:=quiet3.inputs.trans (quiet2.inputs.trans ready1.inputs)}⟩
  · rw [returned3,sp2];exact (words2 _).trans (words1 _)
  · rw [sp3,sp2]
  · rw [regs3 .ax (by decide),ax2,regs1];exact pre.environmentWord
  · rw [regs3 .dx (by decide),dx2,regs1]
  · intro reg ax dx sp;exact (regs3 reg sp).trans ((regs2 reg ax dx).trans (congrFun regs1 reg))

end SlispCompiler.Correctness
