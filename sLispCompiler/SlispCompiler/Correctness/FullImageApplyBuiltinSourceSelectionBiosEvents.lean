import SlispCompiler.Correctness.FullImageApplyBuiltinSelectionBiosEvents
import SlispCompiler.Correctness.FullImageApplySymbolicSourceHeaderBiosEvents

/- Source budget constructors supply fields; shared builtinKind determines the
actual target and prefix count. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageBuiltinKindEntry : AssemblyLisp.BuiltinKind → Word
  | .resolve => 329 | .atom => 367 | .print => 159 | .read => 180 | .car => 385 | .cdr => 384 | .cons | .eq => 276

def fullImageBuiltinKindPrefixCount : AssemblyLisp.BuiltinKind → Nat
  | .resolve => 4 | .atom => 6 | .print => 8 | .read => 10 | .car => 12 | .cdr | .cons | .eq => 14

theorem fullImage_builtin_selection_kind {symbol : Nat} (low : symbol≤50) (notAtom : symbol≠50) :
    fullImageBuiltinSelectionTarget symbol=fullImageBuiltinKindEntry (AssemblyLisp.builtinKind symbol) ∧
    6+fullImageBuiltinSelectionCount symbol=fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol) := by
  have notAbove : ¬50<symbol := by omega
  by_cases print : symbol=28 <;> by_cases read : symbol=23 <;> by_cases car : symbol=34 <;>
    by_cases cdr : symbol<42 <;> by_cases cons : symbol=42
  all_goals simp [fullImageBuiltinSelectionTarget,fullImageBuiltinSelectionCount,
    fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount,AssemblyLisp.builtinKind,notAbove,notAtom,print,read,car,cdr,cons]

/-- Complete source-derived low non-ATOM builtin selection, including noncanonical
CDR/EQ interval tags. The source fields are derived from actual constructors. -/
theorem fullCompile_apply_builtin_source_selection_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {localEnvironment arguments result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {policy : AssemblyConcrete.StackPolicy}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol≤50) (notAtom : symbol≠50)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest final events,
      AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol)) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=fullImageBuiltinKindEntry (AssemblyLisp.builtinKind symbol) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr first ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨first,rest,cell⟩ := runtime_apply_symbolic_low_fetch source bounded
  obtain ⟨final,events,run,cpu,core,bios,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩ :=
    fullCompile_apply_builtin_selection_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data cell
      functionWord bounded notAtom argumentWord entry platform quiet
  obtain ⟨target,count⟩ := fullImage_builtin_selection_kind bounded notAtom
  rw [target] at ip
  rw [count] at cpu core bios
  exact ⟨first,rest,final,events,cell,run,cpu,core,bios,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩

/-- All bounded symbolic source constructors reach their actual selected entry.
High resolve performs no first read; all low builtins execute the real read. -/
theorem fullCompile_apply_symbolic_source_selection_total_bios_events
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat} {localEnvironment arguments result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {policy : AssemblyConcrete.StackPolicy}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (bounded : symbol<32768)
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest final events,
      (symbol≤50 → AssemblyLisp.fetch semantic.eval arguments=some (first,rest)) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps (fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol)) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (fullImageBuiltinKindPrefixCount (AssemblyLisp.builtinKind symbol)) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=fullImageBuiltinKindEntry (AssemblyLisp.builtinKind symbol) ∧
      final.bus.machine.arch.regs .di=(if 50<symbol then before.bus.machine.arch.regs .di else SectorLisp.X86.encodePtr first) ∧
      (symbol≤50 → SectorLisp.X86.PtrInHeap semantic.eval.data.next first) ∧
      SectorLisp.X86.BuiltinHeaderFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  by_cases above : 50<symbol
  · obtain ⟨first,rest,final,events,cell,run,cpu,core,bios,arch,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩ :=
      fullCompile_apply_symbolic_source_header_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data source
        functionWord bounded argumentWord entry platform quiet
    refine ⟨first,rest,final,events,cell,run,?_,?_,?_,?_,di,firstBound,frame,common,dataFinal,words,quietFinal⟩
    · simpa [above,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using cpu
    · simpa [above,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using core
    · simpa [above,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using bios
    · simpa [above,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using ip
  · have low : symbol≤50 := by omega
    by_cases atom : symbol=50
    · obtain ⟨first,rest,final,events,cell,run,cpu,core,bios,arch,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩ :=
        fullCompile_apply_symbolic_source_header_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data source
          functionWord bounded argumentWord entry platform quiet
      refine ⟨first,rest,final,events,cell,run,?_,?_,?_,?_,di,firstBound,frame,common,dataFinal,words,quietFinal⟩
      · simpa [above,atom,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using cpu
      · simpa [above,atom,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using core
      · simpa [above,atom,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using bios
      · simpa [above,atom,AssemblyLisp.builtinKind,fullImageBuiltinKindEntry,fullImageBuiltinKindPrefixCount] using ip
    · obtain ⟨first,rest,final,events,cell,run,cpu,core,bios,ip,di,firstBound,frame,common,dataFinal,words,quietFinal⟩ :=
        fullCompile_apply_builtin_source_selection_bios_events auxiliary world profiles haltProfile waitProfile compiled pre data source
          functionWord low atom argumentWord entry platform quiet
      exact ⟨first,rest,final,events,fun _ => cell,run,cpu,core,bios,ip,by simpa [above] using di,
        fun _ => firstBound,frame,common,dataFinal,words,quietFinal⟩
end SlispCompiler.Correctness
