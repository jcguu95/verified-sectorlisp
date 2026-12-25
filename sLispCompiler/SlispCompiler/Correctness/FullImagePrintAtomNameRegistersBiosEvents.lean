import SlispCompiler.Correctness.FullImagePrintAtomNameBiosEvents
import SlispCompiler.Correctness.FullImagePrintAtomIterationRegistersBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Complete AX from genuine source LODSB/TEST/JNE. Aided by Muse Spark and Codex. -/
theorem fullCompile_print_atom_name_registers_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve offset index : Nat} {name : List Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=174)
    (found : AssemblyConcrete.runtimeNames semantic offset=some name) (inside : index≤name.length)
    (si : before.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+index))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if index=name.length then 179 else 167) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=(if h : index<name.length then name[index] else 0) ∧
      final.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+index+1) ∧
      final.bus.machine.arch.flags.zero=decide (index=name.length) ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ wordOffset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset) ∧
      FullImageNativeEventReady before final ∧
      final.bus.machine.prefetch.bytes=(if index=name.length then [0xc3] else []) ∧
      final.bus.machine.prefetch.nextOffset=(if index=name.length then 180 else 167) ∧
      final.bus.machine.arch.regs .ax=AssemblyPrinter.replaceLow (before.bus.machine.arch.regs .ax) (if h : index<name.length then name[index] else 0) := by
  obtain ⟨value,zero⟩ := fullImage_print_name_lodsb_value pre found inside si
  obtain ⟨final,events,run,cpu,core,bios,ip,al,siFinal,zeroFinal,regs,memory,segments,common,loaded,words,ready,queue,cursor,ax⟩ :=
    fullCompile_print_atom_iteration_registers_bios_events world auxiliary profiles haltProfile waitProfile compiled pre data entry platform quiet
  rw [zero] at ip zeroFinal queue cursor
  have pointer : final.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+index+1) := by
    rw [siFinal,si];exact BitVec.ofNat_add_ofNat (offset+index) 1
  exact ⟨final,events,run,cpu,core,bios,by simpa only [decide_eq_true_eq] using ip,al.trans value,pointer,zeroFinal,regs,memory,
    segments,common,loaded,words,ready,by simpa only [decide_eq_true_eq] using queue,by simpa only [decide_eq_true_eq] using cursor,by rw [ax,value]⟩
end SlispCompiler.Correctness
