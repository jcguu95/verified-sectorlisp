import SlispCompiler.Correctness.FullImagePrintAtomNameRegistersBiosEvents
import SlispCompiler.Correctness.FullImageRuntimeRetLiveExecution

/- Actual source name NUL and queued RET179 return through real SS:SP.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_print_atom_terminator_registers_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve offset : Nat} {name : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=174)
    (found : AssemblyConcrete.runtimeNames semantic offset=some name)
    (si : before.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+name.length))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=0 ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+name.length+1) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ wordOffset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset) ∧
      FullImageGcRecursiveEventQuiet before final ∧
      final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) 0 := by
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,ip1,al1,si1,zero1,regs1,memory1,segments1,pre1,data1,words1,ready1,queue1,cursor1,ax1⟩ :=
    fullCompile_print_atom_name_registers_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry found (Nat.le_refl _) si platform quiet
  simp only [ite_true,decide_true,Nat.lt_irrefl,dif_neg] at ip1 al1 queue1 cursor1 ax1
  have sp1 : middle.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := regs1 .sp (by decide) (by decide)
  have upper1 : (middle.bus.machine.arch.regs .sp).toNat+3<32768 := by rw [sp1];exact upper
  have window := fullCompile_print_body_originalWindow (offset:=179) (length:=1) compiled pre1.runtimeWrites (Or.inr ⟨by decide,by decide⟩)
  have opcode : middle.bus.machine.arch.memory (SectorLisp.X86.physical (middle.bus.machine.arch.segments .cs) middle.bus.machine.arch.ip)=0xc3 := by
    rw [ip1,pre1.codeSegment];exact (window 0 (by decide)).trans (by decide)
  obtain ⟨final,event2,run2,core2,cpu2,bios2,arch2,ip2,sp2,regs2,pre2,words2,quiet2⟩ :=
    fullImage_runtime_ret_live_execution world true profiles haltProfile waitProfile pre1 opcode queue1
      (by rw [cursor1,ip1];rfl) upper1 platform {ready1 with inputs:=rfl}
  have cpu : SectorLisp.X86.RuntimeCore.Steps 4 before.bus.machine.arch final.bus.machine.arch :=
    fullImageConsCpu_steps_trans cpu1 (.succ cpu2 (.zero _))
  have memory2 : final.bus.machine.arch.memory=middle.bus.machine.arch.memory := by rw [arch2];rfl
  have segments2 : final.bus.machine.arch.segments=middle.bus.machine.arch.segments := by rw [arch2];rfl
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    intro i byte member;rw [memory2];exact data1 i byte member
  have alZero : SectorLisp.X86.readByteReg middle.bus.machine.arch .al=0 := by simpa using al1
  have al : SectorLisp.X86.readByteReg final.bus.machine.arch .al=0 := by
    have ax := regs2 .ax (by decide)
    unfold SectorLisp.X86.readByteReg
    change BitVec.ofNat 8 ((final.bus.machine.arch.regs .ax).toNat/1)=0
    rw [ax];exact alZero

  exact ⟨final,_,RunControl.steps_trans run1 (.next run2 (.refl _)),cpu,
    SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu world,
    by rw [ip2,sp1];exact words1 _,al,(regs2 .si (by decide)).trans si1,by rw [sp2,sp1],
    fun reg ax si sp => (regs2 reg sp).trans (regs1 reg ax si),memory2.trans memory1,segments2.trans segments1,
    pre2,loaded,fun wordOffset => (words2 wordOffset).trans (words1 wordOffset),
    {quiet2 with inputs:=quiet2.inputs.trans ready1.inputs},(regs2 .ax (by decide)).trans ax1⟩
end SlispCompiler.Correctness
