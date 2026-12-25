import SlispCompiler.Correctness.FullImageEvalEntryBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual recursive CALL and selected-body tail transfer use distinct entries. -/
inductive FullImageEvalIngress where
  | patched | native
  deriving DecidableEq, Repr

def FullImageEvalIngress.offset (ingress : FullImageEvalIngress) (image : Image) : Nat :=
  match ingress with | .patched => 409 | .native => image.entry+13

def FullImageEvalIngress.guardCount : FullImageEvalIngress → Nat
  | .patched => 5 | .native => 4

/-- Both entries derive the same source-preserving label-5 boundary using
actual compiler code. The native tail entry executes no extra 409 jump. -/
theorem fullCompile_eval_ingress_guard_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target, ∃ final : InputControl.State Memory, ∃ events,
      lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps ingress.guardCount before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution ingress.guardCount before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageGcRecursiveEventQuiet before final := by
  cases ingress with
  | patched => exact fullCompile_eval_patch_guard5_bios_events biosWorld profiles haltProfile waitProfile compiled pre entry data nativeReserve platform quiet
  | native => exact fullCompile_eval_guard_dispatch4_bios_events biosWorld profiles haltProfile waitProfile compiled pre entry data nativeReserve platform quiet

end SlispCompiler.Correctness
