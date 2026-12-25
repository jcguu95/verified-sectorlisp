import SlispCompiler.Correctness.FullImageNilRetEvents
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Preserved original C3 at468 is an actual CPU decoder certificate;
RET reads the real SS:SP word and is never represented as a BIOS service. -/
theorem fullCompile_gc_ret_returned_cpu {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=468) :
    SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageGcRetReturned profiles before).bus.machine.arch := by
  have loaded := (fullCompile_gcCall_originalWindow compiled runtime
    (offset:=465) (by decide) (by decide)).subwindow (skip:=3) (kept:=1) (by decide)
  have fetched := fetch_runtimeOriginalWindow_prefix loaded cs entry (by decide) (by rw [SectorLisp.X86.Binary.size];decide)
  have actual : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[195] := by simpa [show SectorLisp.X86.binaryByte 468=195 by rfl] using fetched
  have decoded : SectorLisp.X86.RuntimeCore.decode ([195] ++ (SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.core .ret)),1) := by rfl
  rw [← actual,List.take_append_drop] at decoded
  exact SectorLisp.X86.ArchitectureCore.base_step_restrict decoded
    (fullCompile_gc_ret_returned_core profiles before compiled runtime cs entry)

theorem fullCompile_nil_ret_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=468)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.execute .ret 1 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,event,run,core,arch,ip,sp,regs,common,loaded,words,resumed⟩ :=
    fullCompile_nil_ret_events profiles haltProfile waitProfile compiled pre data entry upper platform quiet
  have cpu := fullCompile_gc_ret_returned_cpu profiles before compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  exact ⟨final,event,run,core,bios,arch,ip,sp,regs,common,loaded,words,resumed⟩

end SlispCompiler.Correctness
