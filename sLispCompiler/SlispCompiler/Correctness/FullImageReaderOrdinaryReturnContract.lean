import SlispCompiler.Correctness.FullImageListSourceScanExists
import SlispCompiler.Correctness.FullImageReturnedExecutionResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Ordinary reader return duty preserves the full original source output,
   world and ledger. Current entry bounds permit caller32766; returned
   resources permit32768. Definitions do not assert completed induction.
   Aided by Muse Spark and Codex. -/
def FullImageReaderOrdinaryReturn (image : Image) (source finalState : AssemblyReader.ReaderState)
    (value : Ptr) (observations : List SectorLisp.X86.BiosEvent)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (environment : InterruptLifecycle.Environment Memory)
    (before : InputControl.State Memory) (limit reserve : Nat) : Prop :=
  ∃ (final : InputControl.State Memory) (events : List RunControl.Event) (count : Nat) (finalCursor : Word),
    RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
    SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
    SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch source.eval.world finalState.eval.world observations ∧
    FullImageReturnedExecutionPre image (AssemblyConcrete.readerOutput finalState) final.bus.machine.arch limit (reserve+2) ∧
    FullImageKeyboardEnvironment final.bus.machine.arch finalState.eval.world finalCursor ∧
    final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
    final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
    final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr value ∧
    SectorLisp.X86.readByteReg final.bus.machine.arch .dl=finalState.pending ∧
    final.bus.machine.arch.regs .bp=finalState.eval.cache ∧
    SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
    SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
    (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
    FullImageGcRecursiveEventQuiet before final

def FullImageListOrdinaryReturnContract (image : Image) (source finalState : AssemblyReader.ReaderState)
    (value : Ptr) (observations : List SectorLisp.X86.BiosEvent) (budget : Nat) : Prop :=
  ∀ (_auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory},
    FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve →
    FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor → budget≤reserve →
    SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending →
    lookupLabel image.labels 8=.ok target → before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) →
    (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+budget≤(before.bus.machine.arch.regs .sp).toNat →
    32768+4*finalState.eval.data.next+source.eval.world.keys.length+2<65534 →
    32768+4*finalState.eval.data.next+source.eval.world.keys.length+1≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat →
    finalState.eval.data.next<8192 → finalState.finish≤image.layout.symbolLimit → finalState.finish≤limit →
    (∀ symbol car cdr,source.eval.atomicFields symbol=some (car,cdr) → symbol+3<source.finish) →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    FullImageReaderOrdinaryReturn image source finalState value observations profiles haltProfile waitProfile environment before limit reserve

def FullImageObjectOrdinaryReturnContract (image : Image) (token : List Byte)
    (source finalState : AssemblyReader.ReaderState) (value : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (budget : Nat) : Prop :=
  ∀ (_auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {limit reserve target : Nat} {keyboardCursor : Word}
    {environment : InterruptLifecycle.Environment Memory},
    FullImageExecutionPre image (AssemblyConcrete.readerOutput source) before.bus.machine.arch limit reserve →
    FullImageKeyboardEnvironment before.bus.machine.arch source.eval.world keyboardCursor → budget≤reserve →
    SectorLisp.X86.readByteReg before.bus.machine.arch .dl=source.pending →
    lookupLabel image.labels (if token=[40] then 8 else 12)=.ok target → before.bus.machine.arch.ip=BitVec.ofNat 16 (target+12) →
    SectorLisp.X86.ScratchTokenRep before.bus.machine.arch (32768+4*source.eval.data.next) token →
    before.bus.machine.arch.regs .di=BitVec.ofNat 16 (32768+4*source.eval.data.next+token.length) →
    32768+4*source.eval.data.next+token.length+1<65536 →
    (SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc).toNat+budget≤(before.bus.machine.arch.regs .sp).toNat →
    32768+4*finalState.eval.data.next+source.eval.world.keys.length+2<65534 →
    32768+4*finalState.eval.data.next+source.eval.world.keys.length+1≤(SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe).toNat →
    finalState.eval.data.next<8192 → finalState.finish≤image.layout.symbolLimit → finalState.finish≤limit →
    (∀ symbol car cdr,source.eval.atomicFields symbol=some (car,cdr) → symbol+3<source.finish) →
    environment.platform=OperandBus.ramPlatform → FullImageGcRecursiveEventQuiet before before →
    FullImageReaderOrdinaryReturn image source finalState value observations profiles haltProfile waitProfile environment before limit reserve

theorem fullImage_list_stack_local_execution_reserve {context : AssemblyReader.ReaderContext}
    {source finalState : AssemblyReader.ReaderState} {value : Ptr} {events : List SectorLisp.X86.BiosEvent} {budget reserve : Nat}
    (certificate : AssemblyReader.ListStack context source finalState value events budget) (covered : budget≤reserve) : 14≤reserve := by
  have allowance := AssemblyReader.list_stack_local certificate
  change 16≤budget at allowance
  omega
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_list_stack_local_execution_reserve
