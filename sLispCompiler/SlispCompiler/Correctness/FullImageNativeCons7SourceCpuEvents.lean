import SlispCompiler.Correctness.FullImageNativeCons7CpuEvents
import SlispCompiler.Correctness.FullImageConsReturnedCpuSteps
import SlispCompiler.Correctness.FullImageConsReturnedResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- One actual native allocation/tail witness carries source runtimeAlloc,
its fresh result and preserved CDR/argument-tail registers to the real return. -/
theorem fullCompile_native_cons7_source_cpu_events {text : String} {image : Image} {target : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment p q : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (capacity : semantic.eval.data.next+1<8192)
    (staticBound : image.initialHeap.size≤semantic.eval.data.next)
    (car : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr p) (cdr : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr q)
    (hp : SectorLisp.X86.PtrInHeap semantic.eval.data.next p) (hq : SectorLisp.X86.PtrInHeap semantic.eval.data.next q)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (found : lookupLabel image.labels 6=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+24))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image (AssemblyConcrete.runtimeAlloc semantic p q) final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr q ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.memory=(SectorLisp.X86.cons6 before.bus.machine.arch).memory ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word, offset.toNat+1<32768 → SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,run,core,memory,regs,segments,flags,ip,runtime,native,lastData,words,lastQuiet⟩ :=
    fullCompile_native_cons7_cpu_events profiles haltProfile waitProfile compiled pre data capacity staticBound found entry platform quiet
  have common := fullImageCons_returned_common compiled pre capacity car cdr hp hq upper memory regs segments
    (congrArg (fun f => f.direction) flags) runtime native
  have ax : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodeCell semantic.eval.data.next := by
    rw [regs,SectorLisp.X86.cons6_regs];exact pre.representation.runtime.evaluation.heap.frontier
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr q := by rw [regs,SectorLisp.X86.cons6_regs];exact cdr
  exact ⟨final,events,run,core,common,ip,ax,di,by rw [regs,SectorLisp.X86.cons6_regs],
    by rw [regs,SectorLisp.X86.cons6_regs],memory,lastData,words,lastQuiet⟩

end SlispCompiler.Correctness
