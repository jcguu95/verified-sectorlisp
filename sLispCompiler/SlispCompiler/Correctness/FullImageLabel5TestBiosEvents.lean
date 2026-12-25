import SlispCompiler.Correctness.FullImageLabel5CpuSites
import SlispCompiler.Correctness.FullImageLabel5TestEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual compiled label5 reads both TEST bytes from native RAM, at either
alignment. Its untouched natural queue retains the following byte when odd. -/
theorem fullCompile_label5_test_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve target : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 5=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 target)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute auxiliary nativeLabel5TestInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageNativeTestAxConsumed false before.bus.machine target).prefetch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨site,label,lower,code⟩ := fullCompile_nativeLabel5TestCode compiled
  have same : site=target := by rw [found] at label;exact (Except.ok.inj label).symm
  subst site
  have length := congrArg List.length code
  simp only [List.length_take,List.length_drop,List.length_map,List.length_cons,List.length_nil] at length
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : target+2≤65536 := by omega
  have loaded := nativeLabel5TestLoaded_of_code lower (by simpa only [nativeLabel5TestBytes] using code) pre.nativeCode
  have bytes : FullImageNativeTestAxBytes before.bus.machine target := by
    constructor
    · rw [pre.codeSegment];exact loaded 0 0x85 (by simp [nativeLabel5TestBytes])
    · rw [pre.codeSegment];exact loaded 1 0xc0 (by simp [nativeLabel5TestBytes])
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,execution,core,arch,common,loadedData,prefetch,words,quiet⟩ := fullImage_native_test_ax_execution (auxiliary := auxiliary) false profiles haltProfile waitProfile pre data bytes fixed bound entry queue next
    (by intro impossible;cases impossible) platform ready

  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch]
    have known := fullImage_native_test_ax_returned_cpu false profiles target auxiliary before bytes entry
    rw [fullImage_native_test_ax_returned_arch,fullImage_native_test_ax_arch] at known
    exact known
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := .cpu cpu (.zero _ biosWorld)
  exact ⟨final,event,execution,core,bios,arch,common,loadedData,prefetch,words,quiet⟩

end SlispCompiler.Correctness
