import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageNativeCons14SourceCpuEvents
import SlispCompiler.Correctness.FullImageConsPatchCpuResources
import SlispCompiler.Correctness.FullImageConsGuard3CpuEvents
import SlispCompiler.Correctness.FullImageConsHeapGuard3CpuEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual patched240/native guards/allocation/RET refine source allocation
in14 instructions. Bounds determine guard success; the real caller word
determines the return IP. This applies to either Pairlis Cons invocation. -/
theorem fullCompile_native_cons14_source_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment p q : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=240)
    (nativeReserve : 15904≤reserve) (capacity : semantic.eval.data.next+1<8192)
    (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (car : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr p) (cdr : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q)
    (hp : SectorLisp.X86.PtrInHeap semantic.eval.data.next p) (hq : SectorLisp.X86.PtrInHeap semantic.eval.data.next q)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 14 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 14 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc semantic p q) final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,run,cpu,common,ip,ax,di,si,sp,loaded,words,resumed⟩ :=
    fullCompile_native_cons14_source_cpu_events profiles haltProfile waitProfile compiled pre data entry nativeReserve capacity staticBound
      car cdr hp hq upper platform quiet
  exact ⟨final,events,run,SectorLisp.X86.ArchitectureCore.base_steps_lift cpu,SectorLisp.X86.bios_execution_base_steps cpu biosWorld,
    common,ip,ax,di,si,sp,loaded,words,resumed⟩
end SlispCompiler.Correctness
