import SlispCompiler.Correctness.FullImageBuiltinLowHeaderBiosEvents

/- Both actual symbolic routes; a current argument fetch is required only on the low route.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem fullCompile_apply_builtin_header_total_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve : Nat} {localEnvironment arguments first rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (lowCell : symbol≤50 → AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol<32768) (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (if 50<symbol then 4 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (if 50<symbol then 4 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (if 50<symbol then 4 else 6) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=(if 50<symbol then SectorLisp.X86.builtinHeader2 (SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch)
        else SectorLisp.X86.builtinHeader4 (SectorLisp.X86.applyDispatch auxiliary before.bus.machine.arch)) ∧
      final.bus.machine.arch.ip=(if 50<symbol then 329 else if symbol=50 then 367 else 260) ∧
      final.bus.machine.arch.regs .di=(if 50<symbol then before.bus.machine.arch.regs .di else SectorLisp.X86.encodePtr first) ∧
      (symbol≤50 → SectorLisp.X86.PtrInHeap semantic.eval.data.next first) ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  by_cases above : 50<symbol
  · obtain ⟨final,events,run,cpu,core,bios,arch,ip,common,dataFinal,frame,words,quietFinal⟩ :=
      fullCompile_apply_builtin_dispatch_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data
        entry functionWord bounded platform quiet
    have headerFrame : SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch :=
      ⟨frame.memory,frame.segments,fun reg apart => congrFun frame.registers reg,frame.direction,frame.interrupt,frame.trap⟩
    refine ⟨final,events,run,?_,?_,?_,?_,?_,?_,?_,headerFrame,common,dataFinal,words,quietFinal⟩
    · simpa only [if_pos above] using cpu
    · simpa only [if_pos above] using core
    · simpa only [if_pos above] using bios
    · simpa only [if_pos above] using arch
    · simpa only [if_pos above] using ip
    · simpa only [if_pos above] using congrFun frame.registers .di
    · intro low;omega
  · have low : symbol≤50 := by omega
    obtain ⟨final,events,run,cpu,core,bios,arch,ip,firstWord,firstBound,frame,common,dataFinal,words,quietFinal⟩ :=
      fullCompile_apply_low_builtin_header_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data
        (lowCell low) functionWord low argumentWord entry platform quiet
    refine ⟨final,events,run,?_,?_,?_,?_,?_,?_,fun _ => firstBound,frame,common,dataFinal,words,quietFinal⟩
    · simpa only [if_neg above] using cpu
    · simpa only [if_neg above] using core
    · simpa only [if_neg above] using bios
    · simpa only [if_neg above] using arch
    · simpa only [if_neg above] using ip
    · simpa only [if_neg above] using firstWord
end SlispCompiler.Correctness
