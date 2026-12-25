import SlispCompiler.Correctness.FullImagePrintNameSuffixBiosEvents
import SlispCompiler.Correctness.FullImageExecutionReturnedReserve

/- Source atom PrintObjectBudget constructs the whole patched170 printer.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

theorem fullImage_print_atom_budget_offset_bound {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {machine : ArchitecturalState} {offset limit reserve sourceReserve : Nat}
    {registers outRegisters : AssemblyPrinter.PrintRegisters} {requests : List SectorLisp.X86.TeletypeRequest}
    (pre : FullImageExecutionPre image semantic machine limit reserve)
    (meaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic) (.atom offset)
      registers outRegisters requests sourceReserve) : offset<32768 := by
  cases meaning with
  | atom found nonzero =>
    rename_i name
    have represented := (SectorLisp.X86.symbol_scan_to_table pre.representation.runtime.symbols offset name found).2
    have := represented.bound;omega

theorem fullCompile_print_atom_body_budget_bios_events
    (world : SectorLisp.X86.BiosWorld) (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {offset limit sourceReserve reserve : Nat}
    {outRegisters : AssemblyPrinter.PrintRegisters} {requests : List SectorLisp.X86.TeletypeRequest}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (meaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic) (.atom offset)
      (SectorLisp.X86.printRegistersOf before.bus.machine.arch) outRegisters requests sourceReserve)
    (nativeReserve : 15904≤reserve) (entry : before.bus.machine.arch.ip=174) (si : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.atom offset))
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ count final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world
        {world with teletype:=world.teletype++requests} (requests.map SectorLisp.X86.BiosEvent.teletype) ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      SectorLisp.X86.printRegistersOf final.bus.machine.arch=outRegisters ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      (∀ wordOffset : Word,(before.bus.machine.arch.regs .sp).toNat≤wordOffset.toNat → wordOffset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss wordOffset=SectorLisp.X86.loadWord before.bus.machine.arch .ss wordOffset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  cases meaning with
  | atom found nonzero =>
    rename_i name
    have sourceSi : before.bus.machine.arch.regs .si=BitVec.ofNat 16 (offset+0) := by
      simpa only [SectorLisp.X86.encodePtr,Nat.add_zero] using si
    obtain ⟨count,final,events1,run1,core1,bios1,ip1,sp1,si1,pair1,regs1,segments1,pre1,data1,stub1,words1,quiet1⟩ :=
      fullCompile_print_name_suffix_bios_events (index:=0) world auxiliary testAuxiliary profiles haltProfile waitProfile compiled pre data
        stub entry found (by omega) sourceSi nativeReserve upper platform quiet
    rw [fullImage_print_context_execution pre] at bios1
    rw [List.drop_zero] at bios1 pair1
    exact ⟨count,final,events1,run1,core1,bios1,ip1,sp1,pair1,regs1,segments1,
      pre1.restore_returned_reserve pre.room sp1,data1,stub1,words1,quiet1⟩

end SlispCompiler.Correctness
