import SlispCompiler.Correctness.FullImagePrintAtomBodyBudgetReturnBoundaryBiosEvents
import SlispCompiler.Correctness.FullImagePrintAtomBodyBudgetBiosEvents

/- Machine induction predicates retain source results, observations and original resources.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

def fullImagePrintObjectBodyEntry (pointer : Ptr) : Word :=
  BitVec.ofNat 16 (if decide (32768≤(SectorLisp.X86.encodePtr pointer).toNat) then 122 else 174)

def FullImagePrintBudgetResult (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before : InputControl.State Memory) (world : SectorLisp.X86.BiosWorld)
    (out : AssemblyPrinter.PrintRegisters) (requests : List SectorLisp.X86.TeletypeRequest) (limit reserve : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∃ count final events,
    RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
    SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world
      {world with teletype:=world.teletype++requests} (requests.map SectorLisp.X86.BiosEvent.teletype) ∧
    final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
    final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
    SectorLisp.X86.printRegistersOf final.bus.machine.arch=out ∧
    (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.dx → reg≠SectorLisp.X86.Reg.si → reg≠SectorLisp.X86.Reg.sp →
      final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
    FullImageReturnedExecutionPre image semantic final.bus.machine.arch limit (reserve+2) ∧
    DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
    (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
    FullImageGcRecursiveEventQuiet before final

def FullImagePrintObjectBodyRefinement (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (pointer : Ptr) (registers out : AssemblyPrinter.PrintRegisters) (requests : List SectorLisp.X86.TeletypeRequest)
    (sourceReserve limit : Nat) (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (world : SectorLisp.X86.BiosWorld) (before : InputControl.State Memory) (spare : Nat),
    FullImageExecutionPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spare) →
    DataBytesLoaded image before.bus.machine.arch → FullImageTeletypeStubLoaded before.bus.machine.arch →
    before.bus.machine.arch.ip=fullImagePrintObjectBodyEntry pointer →
    before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer →
    SectorLisp.X86.printRegistersOf before.bus.machine.arch=registers →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    FullImagePrintBudgetResult image semantic before world out requests limit (15904+sourceReserve+spare)
      environment profiles haltProfile waitProfile

def FullImagePrintListBodyRefinement (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (address : Nat) (marker : Byte) (registers out : AssemblyPrinter.PrintRegisters) (requests : List SectorLisp.X86.TeletypeRequest)
    (sourceReserve limit : Nat) (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (world : SectorLisp.X86.BiosWorld) (before : InputControl.State Memory) (spare : Nat),
    FullImageExecutionPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spare) →
    DataBytesLoaded image before.bus.machine.arch → FullImageTeletypeStubLoaded before.bus.machine.arch →
    before.bus.machine.arch.ip=124 → before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.cell address) →
    SectorLisp.X86.readByteReg before.bus.machine.arch .al=marker → before.bus.machine.arch.regs .dx=registers.dx →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    FullImagePrintBudgetResult image semantic before world out requests limit (15904+sourceReserve+spare)
      environment profiles haltProfile waitProfile

theorem fullCompile_print_atom_body_refinement
    (auxiliary testAuxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {offset sourceReserve limit : Nat} {registers out : AssemblyPrinter.PrintRegisters}
    {requests : List SectorLisp.X86.TeletypeRequest} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (meaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom offset) registers out requests sourceReserve) :
    FullImagePrintObjectBodyRefinement image semantic (.atom offset) registers out requests sourceReserve limit
      environment profiles haltProfile waitProfile := by
  intro world before spare pre data stub entry si pair platform quiet
  have bound := fullImage_print_atom_budget_offset_bound pre meaning
  have positive : decide (32768≤(SectorLisp.X86.encodePtr (.atom offset)).toNat)=false := by
    change decide (32768≤offset%65536)=false
    simp only [decide_eq_false_iff_not];omega
  have at174 : before.bus.machine.arch.ip=174 := by
    have literal : before.bus.machine.arch.ip=BitVec.ofNat 16 174 := by
      simpa only [fullImagePrintObjectBodyEntry,positive,Bool.false_eq_true,ite_false] using entry
    exact literal.trans rfl
  have actualMeaning : AssemblyPrinter.PrintObjectBudget ⟨0,2⟩ semantic.eval (AssemblyConcrete.runtimeNames semantic)
      (.atom offset) (SectorLisp.X86.printRegistersOf before.bus.machine.arch) out requests sourceReserve := by
    rw [pair];exact meaning
  obtain ⟨count,final,events,run,core,bios,ip,sp,pairFinal,regs,segments,preFinal,dataFinal,stubFinal,words,quietFinal⟩ :=
    fullCompile_print_atom_body_budget_return_boundary_bios_events world auxiliary testAuxiliary profiles haltProfile waitProfile
      compiled pre data stub actualMeaning (by omega) at174 si platform quiet
  exact ⟨count,final,events,run,bios,ip,sp,pairFinal,regs,preFinal,dataFinal,stubFinal,words,quietFinal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_print_atom_body_refinement
