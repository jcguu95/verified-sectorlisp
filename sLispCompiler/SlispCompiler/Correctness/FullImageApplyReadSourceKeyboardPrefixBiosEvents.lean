import SlispCompiler.Correctness.FullImageApplyBuiltinSourceSelectionBiosEvents
import SlispCompiler.Correctness.FullImageEchoQueueReturn
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual source READ selects its real mandatory first read and READ180 entry.
Source resources and the SAME keyboard/InputControl endpoint are retained.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_prefix_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    {keyboardCursor : SectorLisp.X86.Word}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest final events,
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 10 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 10 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=180 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have symbolEq : symbol=23 := by
    by_cases reading : symbol=23
    · exact reading
    · simp [AssemblyLisp.builtinKind,reading] at kind
      repeat first | contradiction | split at kind
  subst symbol
  obtain ⟨first,rest,final,events,cell,run,cpu,core,bios,ip,di,bound,frame,common,loaded,words,resumed⟩ :=
    fullCompile_apply_builtin_source_selection_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data source
      functionWord (by decide) (by decide) argumentWord entry platform quiet
  refine ⟨first,rest,final,events,rfl,cell,run,?_,?_,?_,?_,di,bound,frame,common,loaded,words,resumed,
    stub.memory_frame frame.memory,keyboard.memory_frame frame.memory⟩
  · simpa [AssemblyLisp.builtinKind,fullImageBuiltinKindPrefixCount] using cpu
  · simpa [AssemblyLisp.builtinKind,fullImageBuiltinKindPrefixCount] using core
  · simpa [AssemblyLisp.builtinKind,fullImageBuiltinKindPrefixCount] using bios
  · simpa [AssemblyLisp.builtinKind,fullImageBuiltinKindEntry] using ip
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_prefix_bios_events
