import SlispCompiler.Correctness.FullImagePrintBudgetRefinement
import SlispCompiler.Correctness.FullImagePrintAtomBodyKeyboardEvents
import SlispCompiler.Correctness.FullImagePrintAtomBodyBudgetReturnBoundaryBiosEvents
import SlispCompiler.Correctness.FullImagePrintAtomBodyBudgetBiosEvents

/- Machine induction predicates retain source results, observations and original resources.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def FullImagePrintKeyboardBudgetResult (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (before : InputControl.State Memory) (world : SectorLisp.X86.BiosWorld)
    (out : AssemblyPrinter.PrintRegisters) (requests : List SectorLisp.X86.TeletypeRequest) (limit reserve : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) (keyboardCursor : SectorLisp.X86.Word) : Prop :=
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
    FullImageGcRecursiveEventQuiet before final ∧
    FullImageKeyboardEnvironment final.bus.machine.arch {world with teletype:=world.teletype++requests} keyboardCursor

def FullImagePrintObjectKeyboardRefinement (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (pointer : Ptr) (registers out : AssemblyPrinter.PrintRegisters) (requests : List SectorLisp.X86.TeletypeRequest)
    (sourceReserve limit : Nat) (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (world : SectorLisp.X86.BiosWorld) (before : InputControl.State Memory) (spare : Nat) (keyboardCursor : SectorLisp.X86.Word),
    FullImageExecutionPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spare) →
    DataBytesLoaded image before.bus.machine.arch → FullImageTeletypeStubLoaded before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor →
    before.bus.machine.arch.ip=fullImagePrintObjectBodyEntry pointer →
    before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr pointer →
    SectorLisp.X86.printRegistersOf before.bus.machine.arch=registers →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    FullImagePrintKeyboardBudgetResult image semantic before world out requests limit (15904+sourceReserve+spare)
      environment profiles haltProfile waitProfile keyboardCursor

def FullImagePrintListKeyboardRefinement (image : Image) (semantic : AssemblyConcrete.RuntimeEvalState)
    (address : Nat) (marker : Byte) (registers out : AssemblyPrinter.PrintRegisters) (requests : List SectorLisp.X86.TeletypeRequest)
    (sourceReserve limit : Nat) (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (world : SectorLisp.X86.BiosWorld) (before : InputControl.State Memory) (spare : Nat) (keyboardCursor : SectorLisp.X86.Word),
    FullImageExecutionPre image semantic before.bus.machine.arch limit (15904+sourceReserve+spare) →
    DataBytesLoaded image before.bus.machine.arch → FullImageTeletypeStubLoaded before.bus.machine.arch →
    FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor →
    before.bus.machine.arch.ip=124 → before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr (.cell address) →
    SectorLisp.X86.readByteReg before.bus.machine.arch .al=marker → before.bus.machine.arch.regs .dx=registers.dx →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    FullImagePrintKeyboardBudgetResult image semantic before world out requests limit (15904+sourceReserve+spare)
      environment profiles haltProfile waitProfile keyboardCursor

theorem FullImagePrintKeyboardBudgetResult.to_original {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {world : SectorLisp.X86.BiosWorld} {out : AssemblyPrinter.PrintRegisters}
    {requests : List SectorLisp.X86.TeletypeRequest} {limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (result : FullImagePrintKeyboardBudgetResult image semantic before world out requests limit reserve
      environment profiles haltProfile waitProfile keyboardCursor) :
    FullImagePrintBudgetResult image semantic before world out requests limit reserve environment profiles haltProfile waitProfile := by
  obtain ⟨count,final,events,run,bios,ip,sp,pair,regs,pre,data,stub,words,quiet,keyboard⟩ := result
  exact ⟨count,final,events,run,bios,ip,sp,pair,regs,pre,data,stub,words,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImagePrintKeyboardBudgetResult.to_original
