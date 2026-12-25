import SlispCompiler.Correctness.FullImageBuiltinSymbolSelectionBiosEvents
import SlispCompiler.Correctness.FullImageBuiltinLowHeaderBiosEvents

/- Actual Apply334 through all source-selected byte comparisons.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullCompile_apply_builtin_selection_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve : Nat} {localEnvironment arguments first rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval arguments=some (first,rest))
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol≤50) (notAtom : symbol≠50)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (6+fullImageBuiltinSelectionCount symbol) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (6+fullImageBuiltinSelectionCount symbol) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (6+fullImageBuiltinSelectionCount symbol) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=fullImageBuiltinSelectionTarget symbol ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,events1,run1,cpu1,core1,bios1,arch1,ip1,firstWord,firstBound,frame1,common1,data1,words1,quiet1⟩ :=
    fullCompile_apply_low_builtin_header_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data cell
      functionWord bounded argumentWord entry platform quiet
  have entry1 : middle.bus.machine.arch.ip=260 := by simpa [notAtom] using ip1
  have word1 := (frame1.registers .ax (by decide)).trans functionWord
  obtain ⟨final,events2,trace2,ip2⟩ := fullCompile_builtin_symbol_selection_trace (world:=world) (profiles:=profiles)
    (haltProfile:=haltProfile) (waitProfile:=waitProfile) compiled common1 data1 word1 bounded entry1 platform {quiet1 with inputs:=rfl}
  have cpu := fullImageConsCpu_steps_trans cpu1 trace2.cpu
  have frame : SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch :=
    ⟨trace2.frame.memory.trans frame1.memory,trace2.frame.segments.trans frame1.segments,
      fun reg apart => (congrFun trace2.frame.registers reg).trans (frame1.registers reg apart),
      trace2.frame.direction.trans frame1.direction,trace2.frame.interrupt.trans frame1.interrupt,
      trace2.frame.trap.trans frame1.trap⟩
  exact ⟨final,_,RunControl.steps_trans run1 trace2.run,cpu,fullImageGcArchitectureCore_steps_trans core1 trace2.core,
    SectorLisp.X86.bios_execution_base_steps cpu world,ip2,(congrFun trace2.frame.registers .di).trans firstWord,
    firstBound,frame,trace2.common,trace2.data,fun offset => (trace2.words offset).trans (words1 offset),
    {trace2.quiet with inputs:=trace2.quiet.inputs.trans quiet1.inputs}⟩
end SlispCompiler.Correctness
